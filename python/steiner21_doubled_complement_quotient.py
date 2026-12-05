"""Search a doubled completion by orbit multiplicity and signed orientations."""

import argparse
from collections import defaultdict, deque
from ctypes import CDLL, c_char_p, c_int, c_void_p
from dataclasses import dataclass
from itertools import combinations, product
from json import dumps, loads
from pathlib import Path
from subprocess import TimeoutExpired, run
from tempfile import TemporaryDirectory

from steiner21_check import verify_blocks
from steiner21_doubled_gdd_projection import compatible_profiles, projected_multiplicities
from steiner21_doubled_neighborhood import GROUPS, QUADS, gauge_clauses, read_scaffold


def complement(points):
    return tuple(sorted(point ^ 1 for point in points))


def support(points):
    return tuple(sorted({point // 2 for point in points}))


def bit_assignments(groups):
    return (tuple(2 * group + bit for group, bit in zip(groups, bits))
            for bits in product((0, 1), repeat=len(groups)))


@dataclass
class Orbit:
    block: tuple
    single: int | None
    double: int | None
    node: int
    offset: int = 0


class Quotient:
    def __init__(self, base, owners, free, *, use_signatures=True, focus=None, retain_tails=False):
        self.base = base
        self.frozen = {quad: owner for quad, owner in owners.items() if owner not in free}
        self.variables = 0
        self.clauses = []
        self.base_phases = {quad: self.variable() for quad in sorted(base)}
        self.clauses.extend(gauge_clauses(self.base_phases))
        self.orbits = []
        self.faces = [face for face in combinations(range(20), 4)
                      if len(support(face)) >= 3 and face < complement(face)]
        self.rows = [{} for _ in self.faces]
        self.focus = focus
        self.active_rows = {i for i, face in enumerate(self.faces)
                            if focus is None or set(focus) <= set(face) or set(focus) <= set(complement(face))}
        row_for = {face: i for i, face in enumerate(self.faces)}

        def add_orbit(block, single, double, node, offset=0):
            index = len(self.orbits)
            self.orbits.append(Orbit(block, single, double, node, offset))
            for face in combinations(block, 4):
                other = complement(face)
                row = self.rows[row_for[min(face, other)]]
                if index in row:
                    raise ValueError("a block meets both faces of one orbit")
                row[index] = int(face > other)

        self.directions = {}
        for groups in combinations(GROUPS, 5):
            frozen_forms = [set(quad) - {self.frozen[quad]} for quad in combinations(groups, 4)
                            if quad in self.frozen]
            base_forms = [set(quad) for quad in combinations(groups, 4) if quad in base]
            self.directions[groups] = (set(groups).intersection(*frozen_forms)
                                       .difference(*base_forms))
            signatures = defaultdict(list)
            for block in bit_assignments(groups):
                if block > complement(block):
                    continue
                single = self.variable()
                double = None if frozen_forms else self.variable()
                if double is not None:
                    self.clauses.append((-single, -double))
                add_orbit(block, single, double, len(self.orbits))
                bits = {point // 2: point % 2 for point in block}
                odd = [sum(bits[group] for group in form) % 2 for form in frozen_forms]
                even = [sum(bits[group] for group in form) % 2 for form in base_forms]
                signature = (*even, *(bit ^ odd[0] for bit in odd[1:]))
                signatures[signature].append(single)
                if double is not None:
                    signatures[signature].append(double)
            if use_signatures and len(signatures) > 1:
                selectors = []
                for choices in signatures.values():
                    selector = self.variable()
                    selectors.append(selector)
                    self.clauses.extend((-choice, selector) for choice in choices)
                self.at_most_one(selectors)

        self.free_tails = defaultdict(list)
        for quad in QUADS:
            if quad in base:
                continue
            owner_options = [self.frozen[quad]] if quad in self.frozen else [e for e in quad if e in free]
            for owner in owner_options:
                tail = tuple(g for g in quad if g != owner)
                phase_node = -1 - len(self.orbits)
                for points in bit_assignments(tail):
                    block = tuple(sorted((*points, 2 * owner, 2 * owner + 1)))
                    if block > complement(block):
                        continue
                    if quad in self.frozen:
                        add_orbit(block, None, None, phase_node, sum(points) % 2)
                    else:
                        single, double = self.variable(), self.variable()
                        self.clauses.append((-single, -double))
                        self.free_tails[owner, quad].append(len(self.orbits))
                        add_orbit(block, single, double, len(self.orbits))

        used_orbits = set()
        for row_index, (face, row) in enumerate(zip(self.faces, self.rows)):
            if row_index not in self.active_rows:
                continue
            used_orbits.update(row)
            groups = support(face)
            singles = [self.orbits[i].single for i in row]
            doubles = [self.orbits[i].double for i in row if self.orbits[i].double is not None]
            if groups in self.base_phases:
                phase = self.base_phases[groups]
                doubles.append(phase if sum(face) % 2 else -phase)
            self.cover_row(singles, doubles)
            if not use_signatures:
                continue
            for i, j in combinations(row, 2):
                first, second = self.orbits[i], self.orbits[j]
                if first.single is None or second.single is None:
                    continue
                quint = support(first.block)
                if len(quint) == 5 and quint == support(second.block):
                    omitted = next(g for g in quint if g not in groups)
                    if omitted not in self.directions[quint]:
                        self.clauses.append((-first.single, -second.single))
        if focus is not None:
            if retain_tails:
                used_orbits.update(i for row in self.free_tails.values() for i in row)
            for i, orbit in enumerate(self.orbits):
                if i not in used_orbits:
                    self.clauses.extend((-v,) for v in (orbit.single, orbit.double) if v is not None)

    def variable(self):
        self.variables += 1
        return self.variables

    def at_most_one(self, choices):
        if len(choices) <= 6:
            self.clauses.extend((-a, -b) for a, b in combinations(choices, 2))
            return
        previous = None
        for choice in choices[:-1]:
            prefix = self.variable()
            self.clauses.append((-choice, prefix))
            if previous is not None:
                self.clauses.extend(((-previous, prefix), (-choice, -previous)))
            previous = prefix
        self.clauses.append((-choices[-1], -previous))

    def at_most_two(self, choices):
        if len(choices) <= 6:
            self.clauses.extend((-a, -b, -c) for a, b, c in combinations(choices, 3))
            return
        one = two = None
        for choice in choices:
            next_one, next_two = self.variable(), self.variable()
            self.clauses.append((-choice, next_one))
            if one is not None:
                self.clauses.extend(((-one, next_one), (-one, -choice, next_two)))
            if two is not None:
                self.clauses.extend(((-two, next_two), (-two, -choice)))
            one, two = next_one, next_two

    def cover_row(self, singles, doubles):
        fixed = singles.count(None)
        choices = [single for single in singles if single is not None]
        if fixed > 2:
            self.clauses.append(())
        elif fixed:
            self.clauses.extend((-literal,) for literal in doubles)
            if fixed == 2:
                self.clauses.extend((-literal,) for literal in choices)
            else:
                self.clauses.append(tuple(choices))
                self.at_most_one(choices)
        else:
            using_singles = self.variable()
            self.clauses.extend((-literal, using_singles) for literal in choices)
            self.clauses.extend((-literal, -using_singles) for literal in doubles)
            self.clauses.append((using_singles, *doubles))
            self.clauses.append((-using_singles, *choices))
            self.at_most_one(doubles)
            self.at_most_two(choices)
            for choice in choices:
                self.clauses.append((-choice, *(other for other in choices if other != choice)))

    def count_tails(self, owner, quad, states):
        orbits = [self.orbits[i] for i in self.free_tails[owner, quad]]
        for weights in product(range(3), repeat=len(orbits)):
            count = sum(weights)
            if count in states and states[count] is None:
                continue
            clause = []
            for orbit, weight in zip(orbits, weights):
                if weight == 0:
                    clause.extend((orbit.single, orbit.double))
                else:
                    clause.append(-(orbit.single if weight == 1 else orbit.double))
            if count in states:
                clause.append(states[count])
            self.clauses.append(tuple(clause))

    def fix_profile(self, owner, index):
        supports = [quad for quad in QUADS if (owner, quad) in self.free_tails]
        profiles = projected_multiplicities(owner, supports)
        if not supports or not 0 <= index < len(profiles):
            raise ValueError("invalid projected profile")
        for quad, count in zip(supports, profiles[index]):
            self.count_tails(owner, quad, {count: None})

    def restrict_profiles(self, free, fixed):
        supports = [[quad for quad in QUADS if (owner, quad) in self.free_tails] for owner in free]
        table = [projected_multiplicities(owner, quads) for owner, quads in zip(free, supports)]
        restriction = None if fixed is None else (free.index(fixed[0]), fixed[1])
        _, _, profiles = compatible_profiles(supports, table, restriction, arc_domains=True)
        states = {}
        for group, (owner, quads) in enumerate(zip(free, supports)):
            selectors = {i: self.variable() for i in profiles[group]}
            self.clauses.append(tuple(selectors.values()))
            self.at_most_one(list(selectors.values()))
            for index, quad in enumerate(quads):
                counts = sorted({table[group][i][index] for i in selectors})
                row = {count: self.variable() if len(counts) > 1 else None for count in counts}
                if len(row) > 1:
                    self.at_most_one(list(row.values()))
                    self.clauses.extend((-selector, row[table[group][i][index]]) for i, selector in selectors.items())
                self.count_tails(owner, quad, row)
                states[owner, quad] = row
        for e, f in combinations(free, 2):
            for quad in QUADS:
                if (e, quad) not in states or (f, quad) not in states:
                    continue
                for (a, x), (b, y) in product(states[e, quad].items(), states[f, quad].items()):
                    if a + b > 4:
                        self.clauses.append(tuple(-v for v in (x, y) if v is not None))
        print("projected profile counts", [len(row) for row in table],
              "retained", [len(row) for row in profiles], flush=True)

    def edge(self, reason):
        row, i, j = reason
        if i == j or row not in self.active_rows:
            raise ValueError("a reason must name two different singleton orbits on an active row")
        labels = self.rows[row]
        first, second = self.orbits[i], self.orbits[j]
        return (first.node, second.node,
                1 ^ labels[i] ^ labels[j] ^ first.offset ^ second.offset)

    def check_cycle(self, reasons):
        odd_nodes = set()
        parity = 0
        literals = set()
        for reason in reasons:
            if any(i < 0 for i in reason):
                raise ValueError("negative reason indices")
            a, b, rhs = self.edge(reason)
            for vertex in (a, b):
                odd_nodes.symmetric_difference_update((vertex,))
            parity ^= rhs
            for index in reason[1:]:
                single = self.orbits[index].single
                if single is not None:
                    literals.add(-single)
        if odd_nodes or parity != 1:
            raise ValueError("reason equations do not XOR to a contradiction")
        return tuple(sorted(literals))

    def eager_orientation(self, *, frozen_only=False):
        signs = {node: self.variable() for node in sorted({orbit.node for orbit in self.orbits})}
        for row_index, row in enumerate(self.rows):
            if row_index not in self.active_rows:
                continue
            fixed = [i for i in row if self.orbits[i].single is None]
            if frozen_only and not fixed:
                continue
            possibilities = combinations(row, 2) if not fixed else (
                (fixed[0], i) for i in row if i != fixed[0])
            for i, j in possibilities:
                a, b, rhs = self.edge((row_index, i, j))
                guard = tuple(-single for k in (i, j) if (single := self.orbits[k].single) is not None)
                x, y = signs[a], signs[b]
                required = -y if rhs else y
                self.clauses.extend(((*guard, -x, required), (*guard, x, -required)))
        return signs

    def orientation(self, assignment, *, complete=True):
        edges = []
        for row_index, row in enumerate(self.rows):
            if row_index not in self.active_rows:
                continue
            singles = [i for i in row if self.orbits[i].single is None or self.orbits[i].single in assignment]
            if len(singles) == 2:
                reason = (row_index, *singles)
                edges.append((*self.edge(reason), reason))
            elif len(singles) > 2 or (complete and singles):
                raise ValueError("the solver returned an invalid quotient row")

        # Track a parity spanning forest. A rejected edge and its tree path are a certificate.
        parent = {}
        xor = {}
        sizes = {}
        tree = defaultdict(list)
        contradictions = []

        def find(node):
            if node not in parent:
                parent[node], xor[node], sizes[node] = node, 0, 1
            if parent[node] != node:
                ancestor, distance = find(parent[node])
                xor[node] ^= distance
                parent[node] = ancestor
            return parent[node], xor[node]

        def path(a, b):
            queue = deque([a])
            previous = {a: None}
            while b not in previous:
                node = queue.popleft()
                for neighbor, reason in tree[node]:
                    if neighbor not in previous:
                        previous[neighbor] = node, reason
                        queue.append(neighbor)
            route = []
            while b != a:
                b, reason = previous[b]
                route.append(reason)
            return route

        for a, b, rhs, reason in edges:
            root_a, sign_a = find(a)
            root_b, sign_b = find(b)
            required = rhs ^ sign_a ^ sign_b
            if root_a == root_b:
                if required:
                    contradictions.append([reason, *path(a, b)])
                continue
            if sizes[root_a] < sizes[root_b]:
                root_a, root_b = root_b, root_a
            parent[root_b] = root_a
            xor[root_b] = required
            sizes[root_a] += sizes[root_b]
            tree[a].append((b, reason))
            tree[b].append((a, reason))
        return {node: find(node)[1] for node in parent}, contradictions

    def decode(self, assignment, signs, output):
        blocks = [(*block, 20) for a, b in combinations(GROUPS, 2)
                  for block in [(2 * a, 2 * a + 1, 2 * b, 2 * b + 1)]]
        for quad, variable in self.base_phases.items():
            phase = int(variable in assignment)
            blocks.extend((*face, 20) for face in bit_assignments(quad) if sum(face) % 2 == phase)
        for orbit in self.orbits:
            if orbit.double in assignment:
                blocks.extend((orbit.block, complement(orbit.block)))
            elif orbit.single is None or orbit.single in assignment:
                blocks.append(complement(orbit.block) if signs.get(orbit.node, 0) ^ orbit.offset else orbit.block)
        if self.focus is not None:
            coverage = defaultdict(int)
            for block in blocks:
                for face in combinations(block, 4):
                    coverage[face] += 1
            if any(coverage[self.faces[i]] != 1 or coverage[complement(self.faces[i])] != 1
                   for i in self.active_rows):
                raise ValueError("decoded blocks violate a focused quotient row")
            print(f"verified an orientation of the {len(self.active_rows)} focused rows", flush=True)
            return
        masks = sorted(sum(1 << point for point in block) for block in blocks)
        verify_blocks(masks, "system")
        output.write_text("".join(f"{mask}\n" for mask in masks))
        print(f"verified {len(masks)} blocks in {output}", flush=True)

    def dimacs(self, path):
        with path.open("w") as file:
            print("p cnf", self.variables, len(self.clauses), file=file)
            for clause in self.clauses:
                print(*clause, 0, file=file)


class IncrementalCadical:
    def __init__(self, library):
        self.library = CDLL(str(library))
        prefix = "" if hasattr(self.library, "ccadical_init") else "x_"
        declarations = {
            "init": (c_void_p, []), "release": (None, [c_void_p]),
            "add": (None, [c_void_p, c_int]), "solve": (c_int, [c_void_p]),
            "val": (c_int, [c_void_p, c_int]), "limit": (None, [c_void_p, c_char_p, c_int]),
            "set_option": (None, [c_void_p, c_char_p, c_int]),
        }
        self.api = {}
        for name, (result, arguments) in declarations.items():
            function = getattr(self.library, f"{prefix}ccadical_{name}")
            function.restype, function.argtypes = result, arguments
            self.api[name] = function
        self.solver = self.api["init"]()
        self.api["set_option"](self.solver, b"quiet", 1)

    def add(self, clauses):
        add, solver = self.api["add"], self.solver
        for clause in clauses:
            for literal in clause:
                add(solver, literal)
            add(solver, 0)

    def solve(self, variables, conflicts):
        self.api["limit"](self.solver, b"conflicts", conflicts)
        status = self.api["solve"](self.solver)
        values = ({i for i in range(1, variables + 1) if self.api["val"](self.solver, i) > 0}
                  if status == 10 else None)
        return status, values

    def close(self):
        self.api["release"](self.solver)


def solve_command(cadical, model, filename, seconds):
    model.dimacs(filename)
    try:
        solved = run([cadical, "-q", filename], timeout=seconds, capture_output=True, text=True)
    except TimeoutExpired:
        return 0, None
    if solved.returncode not in (10, 20):
        raise RuntimeError(f"solver exit {solved.returncode}: {solved.stdout} {solved.stderr}")
    assigned = {int(value) for row in solved.stdout.splitlines() if row.startswith("v ")
                for value in row.split()[1:] if int(value) > 0}
    return solved.returncode, assigned if solved.returncode == 10 else None


def search(model, args, filename, seen):
    engine = IncrementalCadical(args.library) if args.library else None
    try:
        if engine:
            engine.add(model.clauses)
        for iteration in range(1, args.iterations + 1):
            status, values = (engine.solve(model.variables, args.conflicts) if engine
                              else solve_command(args.cadical, model, filename, args.seconds))
            if status != 10:
                print(f"{status=} after {iteration - 1} quotient candidates, {len(seen)} cuts", flush=True)
                return
            # The independently checked clauses also guard against a backend model-parsing error.
            if any(not any((literal in values) if literal > 0 else (-literal not in values)
                           for literal in clause) for clause in model.clauses):
                raise ValueError("solver model violates the quotient CNF")
            signs, contradictions = model.orientation(values)
            if not contradictions:
                model.decode(values, signs, args.system)
                return
            accepted = []
            cuts = [(model.check_cycle(cycle), cycle) for cycle in contradictions]
            for clause, cycle in sorted(cuts, key=lambda item: (len(item[0]), item[0])):
                if clause in seen or any(set(old) <= set(clause) for old in accepted):
                    continue
                seen.add(clause)
                accepted.append(clause)
                if args.cuts:
                    with args.cuts.open("a") as file:
                        print(dumps(cycle, separators=(",", ":")), file=file)
                if len(accepted) >= args.cuts_per_iteration:
                    break
            if not accepted:
                raise ValueError("a rejected quotient produced no new cut")
            model.clauses.extend(accepted)
            if engine:
                engine.add(accepted)
            print(f"candidate {iteration}: {len(contradictions)} contradictory edges, "
                  f"{len(accepted)} new cuts, shortest clause {min(map(len, accepted))}", flush=True)
        print(f"iteration limit after {args.iterations} rejected quotient candidates, {len(seen)} cuts", flush=True)
    finally:
        if engine:
            engine.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scaffold", type=Path)
    parser.add_argument("groups", nargs="*", type=int, choices=GROUPS)
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument("--cadical")
    sources.add_argument("--library", type=Path)
    parser.add_argument("--profile", nargs=2, type=int, metavar=("OWNER", "INDEX"))
    parser.add_argument("--projected-profiles", action="store_true")
    parser.add_argument("--no-signatures", action="store_true")
    focus = parser.add_mutually_exclusive_group()
    focus.add_argument("--focus-pair", nargs=2, type=int, metavar=("A", "B"))
    focus.add_argument("--focus-triple", nargs=3, type=int, metavar=("A", "B", "C"))
    parser.add_argument("--force-single", nargs=5, type=int, action="append", default=[],
                        metavar=("A", "B", "C", "D", "E"))
    parser.add_argument("--dimacs", type=Path)
    orientation = parser.add_mutually_exclusive_group()
    orientation.add_argument("--eager", action="store_true")
    orientation.add_argument("--frozen-signs", action="store_true")
    parser.add_argument("--cuts", type=Path)
    parser.add_argument("--replay-cuts", type=Path)
    parser.add_argument("--system", type=Path, default=Path("doubled-quotient-system.txt"))
    parser.add_argument("--iterations", type=int, default=50)
    parser.add_argument("--cuts-per-iteration", type=int, default=100)
    parser.add_argument("--seconds", type=int, default=20)
    parser.add_argument("--conflicts", type=int, default=100000)
    args = parser.parse_args()
    free = tuple(sorted(args.groups))
    if len(free) != len(set(free)) or len(free) > 4:
        parser.error("provide up to four distinct free groups")
    if min(args.iterations, args.cuts_per_iteration, args.seconds, args.conflicts) < 1:
        parser.error("iteration and solver bounds must be positive")
    if args.cuts and args.cuts.exists():
        parser.error("use a fresh cut output path and replay old reasons with --replay-cuts")
    focus_points = args.focus_pair or args.focus_triple
    if focus_points and (len(set(focus_points)) != len(focus_points) or
                         any(not 0 <= point < 20 for point in focus_points)):
        parser.error("provide distinct concrete focus points in 0..19")
    base, owners = read_scaffold(args.scaffold)
    model = Quotient(base, owners, free, use_signatures=not args.no_signatures, focus=focus_points,
                     retain_tails=args.profile is not None or args.projected_profiles)
    choices = {orbit.block: orbit.single for orbit in model.orbits}
    for block in args.force_single:
        block = tuple(sorted(block))
        literal = choices.get(min(block, complement(block)))
        if literal is None:
            parser.error("forced single must name an available optional block orbit")
        model.clauses.append((literal,))
    if args.projected_profiles and free:
        model.restrict_profiles(free, args.profile)
    elif args.profile:
        model.fix_profile(*args.profile)
    if args.eager or args.frozen_signs:
        model.eager_orientation(frozen_only=args.frozen_signs)
    seen = set()
    if args.replay_cuts:
        for line in args.replay_cuts.read_text().splitlines():
            clause = model.check_cycle(loads(line))
            if clause not in seen:
                model.clauses.append(clause)
                seen.add(clause)
    print(f"{free}: {len(model.orbits)} block orbits, {len(model.active_rows)} face rows, "
          f"{model.variables} variables, {len(model.clauses)} clauses, {len(seen)} prior cuts", flush=True)
    if args.cadical or args.library:
        with TemporaryDirectory(prefix="doubled-complement-quotient-") as temporary:
            search(model, args, Path(temporary) / "quotient.cnf", seen)
    if args.dimacs:
        model.dimacs(args.dimacs)


if __name__ == "__main__":
    main()
