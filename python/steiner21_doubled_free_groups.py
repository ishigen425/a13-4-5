"""Check arbitrary full-pair links at selected groups of the doubled scaffold."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, product
from multiprocessing import get_context
from pathlib import Path
from tempfile import TemporaryDirectory

from steiner21_check_owner_neighborhood import checked_certificate
from steiner21_doubled_neighborhood import GROUPS, QUADS, gauge_clauses, read_scaffold


def write_formula(base, owners, free, output, *, normalize_frozen_tail=False, quotient_rows=False,
                  triple_cuts=0, tail_counts=None, rank_caps=False, tails_only=False,
                  required_faces=None, metadata=None, normalize_base=True, transversal_supports=None,
                  required_pairs=None):
    frozen = {quad: owner for quad, owner in owners.items() if owner not in free}
    fixed_pairs = defaultdict(set)
    if tail_counts is not None:
        for (owner, quad), possible in tail_counts.items():
            if possible == {4}:
                if quad in frozen:
                    raise ValueError("two saturated owners of one projected support")
                frozen[quad] = owner
                fixed_pairs[owner].update(combinations([g for g in quad if g != owner], 2))
    variables = 0
    phases = {}
    first_frozen_phase = None
    faces = {}
    pairs = defaultdict(list)
    tail_variables = defaultdict(list)
    triples = defaultdict(list)
    frozen_triple_counts = defaultdict(int)
    transversal_variables = {}
    phased = {}
    blocks = {}
    for quad in QUADS:
        if quad in base or quad in frozen:
            variables += 1
        if quad in base:
            phases[quad] = variables
            if metadata is not None:
                phased[quad, None] = variables
        elif quad in frozen and first_frozen_phase is None:
            first_frozen_phase = variables
        if quad in frozen and metadata is not None:
            phased[quad, frozen[quad]] = variables
        if triple_cuts and quad in frozen:
            groups = tuple(g for g in quad if g != frozen[quad])
            for bits in product((0, 1), repeat=3):
                tail = tuple(2 * g + bit for g, bit in zip(groups, bits))
                triples[tail].append(variables if sum(bits) % 2 else -variables)
                frozen_triple_counts[tail] += 1
        for bits in product((0, 1), repeat=4):
            face = tuple(2 * g + bit for g, bit in zip(quad, bits))
            if quad in base:
                row = [variables if sum(bits) % 2 else -variables]
            elif quad in frozen:
                owner = frozen[quad]
                parity = sum(bit for g, bit in zip(quad, bits) if g != owner) % 2
                row = [variables if parity else -variables]
            else:
                row = []
            faces[face] = row
    for quad in QUADS:
        # Each lifted base or frozen support would conflict with a free tail here.
        if quad in base or quad in frozen:
            continue
        for owner in quad:
            if owner not in free:
                continue
            if tail_counts is not None and max(tail_counts.get((owner, quad), {0})) == 0:
                continue
            tail = tuple(g for g in quad if g != owner)
            for bits in product((0, 1), repeat=3):
                variables += 1
                tail_variables[owner, quad].append(variables)
                points = tuple(2 * g + bit for g, bit in zip(tail, bits))
                if metadata is not None:
                    blocks[variables] = (*points, 2 * owner, 2 * owner + 1)
                if triple_cuts:
                    triples[points].append(variables)
                for pair in combinations(points, 2):
                    pairs[owner, pair].append(variables)
                for bit in (0, 1):
                    faces[tuple(sorted((*points, 2 * owner + bit)))].append(variables)
    if tail_counts is None:
        if len(pairs) != 144 * len(free):
            raise ValueError("missing a free-owner cross-pair row")
    else:
        required_pairs = {(owner, (a, b)) for owner in free for a, b in combinations(range(20), 2)
                          if owner not in (a // 2, b // 2) and a // 2 != b // 2
                          and (a // 2, b // 2) not in fixed_pairs[owner]}
        if set(pairs) != required_pairs:
            raise ValueError("remaining free-owner cross-pair rows do not match saturated profiles")
    if transversal_supports is None:
        transversal_supports = combinations(GROUPS, 5)
    for support in (() if tails_only else transversal_supports):
        first = variables + 1
        for bits in product((0, 1), repeat=5):
            variables += 1
            block = tuple(2 * g + bit for g, bit in zip(support, bits))
            if metadata is not None:
                blocks[variables] = block
            for face in combinations(block, 4):
                faces[face].append(variables)
            if triple_cuts:
                for triple in combinations(block, 3):
                    triples[triple].append(variables)
        if rank_caps:
            transversal_variables[support] = tuple(range(first, variables + 1))
    clauses = list(gauge_clauses(phases)) if normalize_base else []

    def exactly_one(row, require=True):
        nonlocal variables
        if require:
            clauses.append(tuple(row))
        if not quotient_rows or len(row) <= 6:
            clauses.extend((-a, -b) for a, b in combinations(row, 2))
            return
        choices = []
        for start in range(0, len(row), 4):
            part = row[start:start + 4]
            variables += 1
            choices.append(variables)
            clauses.extend((-literal, variables) for literal in part)
            clauses.append((-variables, *part))
            clauses.extend((-a, -b) for a, b in combinations(part, 2))
        clauses.extend((-a, -b) for a, b in combinations(choices, 2))

    for key, row in pairs.items():
        exactly_one(row, require=required_pairs is None or key in required_pairs)
    for face, row in faces.items():
        if tails_only or (required_faces is not None and sum(1 << point for point in face) not in required_faces):
            clauses.extend((-a, -b) for a, b in combinations(row, 2))
            continue
        if not quotient_rows or tuple(point // 2 for point in face) not in frozen:
            exactly_one(row)
        elif face[0] % 2 == 0:
            # Complementary faces on a frozen support have opposite filler literals.
            other = faces[tuple(point ^ 1 for point in face)]
            phase = row[0]
            if other[0] != -phase:
                raise ValueError("frozen owner literals should be complementary")
            exactly_one([*row[1:], *other[1:]])
            clauses.extend((-candidate, -phase) for candidate in row[1:])
            clauses.extend((-candidate, phase) for candidate in other[1:])
    if normalize_frozen_tail and first_frozen_phase is not None:
        # Complementing all bits leaves the base phases fixed and flips this phase.
        clauses.append((-first_frozen_phase,))
    if rank_caps:
        for support, choices in transversal_variables.items():
            bits = {group: 1 << i for i, group in enumerate(support)}
            basis = {}
            used_bits = 0
            for quad in combinations(support, 4):
                if quad not in base and quad not in frozen:
                    continue
                excluded = frozen.get(quad)
                vector = sum(bits[g] for g in quad if g != excluded)
                used_bits |= vector
                while vector:
                    pivot = vector.bit_length()
                    if pivot not in basis:
                        basis[pivot] = vector
                        break
                    vector ^= basis[pivot]
            capacity = 1 << (5 - len(basis) - (used_bits != 31))
            if capacity > 4:
                continue
            previous = []
            for variable in choices:
                thresholds = []
                if len(previous) == capacity:
                    clauses.append((-variable, -previous[-1]))
                for index in range(min(len(previous) + 1, capacity)):
                    variables += 1
                    thresholds.append(variables)
                    if index < len(previous):
                        clauses.append((-previous[index], variables))
                    guard = (-previous[index - 1],) if index else ()
                    clauses.append((-variable, *guard, variables))
                previous = thresholds
    if triple_cuts:
        def add_clause(*literals):
            if not any(literal is True for literal in literals):
                clauses.append(tuple(literal for literal in literals if literal is not False))

        def negate(literal):
            return not literal if isinstance(literal, bool) else -literal

        seen = set()
        for triple in sorted(triples, key=lambda t: (-frozen_triple_counts[t], -len(triples[t]), t)):
            groups = tuple(point // 2 for point in triple)
            if groups in seen:
                continue
            seen.add(groups)
            # Count transversals through this triple and tails owned by groups outside it.
            previous = [True] + [False] * 6
            for i, literal in enumerate(triples[triple], 1):
                thresholds = [True]
                for count in range(1, min(i, 6) + 1):
                    variables += 1
                    here = variables
                    already, lower = previous[count], previous[count - 1]
                    add_clause(negate(already), here)
                    add_clause(negate(lower), -literal, here)
                    add_clause(-here, already, lower)
                    add_clause(-here, already, literal)
                    thresholds.append(here)
                previous = thresholds + [False] * (7 - len(thresholds))
            add_clause(previous[5])
            add_clause(negate(previous[6]))
            if len(seen) == triple_cuts:
                break
    with output.open("w") as file:
        print("p cnf", variables, len(clauses), file=file)
        for clause in clauses:
            print(*clause, 0, file=file)
    if metadata is not None:
        metadata.update(phased=phased, blocks=blocks,
                        pair_rows={key: tuple(row) for key, row in pairs.items()},
                        face_rows={sum(1 << point for point in face): tuple(row) for face, row in faces.items()})
    return tail_variables


def check_case(job):
    free, base, owners, cadical, checker, seconds = job
    with TemporaryDirectory(prefix="steiner-free-group-proof-") as directory:
        formula = Path(directory) / f"groups-{'-'.join(map(str, free))}.cnf"
        write_formula(base, owners, free, formula)
        return *free, *checked_certificate(formula, cadical, checker, seconds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scaffold", type=Path)
    parser.add_argument("--free-count", type=int, required=True, choices=range(1, 11))
    parser.add_argument("--cadical", required=True)
    parser.add_argument("--checker", required=True)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--case-seconds", type=int, default=25)
    parser.add_argument("--skip", action="append", default=[], metavar="GROUPS",
                        help="omit one comma-separated free group set from this audit")
    args = parser.parse_args()
    if args.workers < 1 or args.case_seconds < 1:
        parser.error("the worker count and timeout must be positive")
    base, owners = read_scaffold(args.scaffold)
    try:
        skipped = {tuple(sorted(map(int, entry.split(",")))) for entry in args.skip}
    except ValueError:
        parser.error("skipped group labels must be integers")
    possible = set(combinations(GROUPS, args.free_count))
    if not skipped <= possible:
        parser.error("each skipped set must use the requested number of distinct group labels")
    jobs = [(free, base, owners, args.cadical, args.checker, args.case_seconds)
            for free in sorted(possible - skipped)]
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=get_context("fork")) as pool:
        for result in pool.map(check_case, jobs):
            print(*result, flush=True)


if __name__ == "__main__":
    main()
