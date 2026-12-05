"""Strengthen free-group completion with exact projected GDD multiplicities."""

import argparse
from itertools import combinations, product
from pathlib import Path

from steiner21_doubled_free_groups import GROUPS, read_scaffold, write_formula

PRIME = 1009


def propagate_intervals(lower, upper, rows):
    """Consume exact or interval sum rows until every coordinate interval is stable."""
    while True:
        changed = False
        for columns, minimum, maximum in rows:
            least = sum(lower[i] for i in columns)
            most = sum(upper[i] for i in columns)
            if least > maximum or most < minimum:
                return False
            for i in columns:
                lo = max(lower[i], minimum - most + upper[i])
                hi = min(upper[i], maximum - least + lower[i])
                changed |= lo != lower[i] or hi != upper[i]
                lower[i], upper[i] = lo, hi
        if not changed:
            return True


def projected_multiplicities(owner, supports, *, caps=None, sums=()):
    groups = [group for group in GROUPS if group != owner]
    incidences = [tuple(i for i, quad in enumerate(supports) if a in quad and b in quad)
                  for a, b in combinations(groups, 2)]
    if caps is not None and (len(caps) != len(supports) or any(not 0 <= value <= 4 for value in caps)):
        raise ValueError("each projected support needs a capacity from zero through four")
    if any(not set(subset) <= set(range(len(supports))) for subset, _, _ in sums):
        raise ValueError("projected sum uses an unknown support")
    lower = [0] * len(supports)
    upper = list(caps) if caps is not None else [4] * len(supports)
    if caps is not None or sums:
        rows = [(columns, 4, 4) for columns in incidences]
        rows.extend((tuple(dict.fromkeys(subset)), lo, hi) for subset, lo, hi in sums)
        if any(lo > hi for _, lo, hi in rows) or not propagate_intervals(lower, upper, rows):
            return []
    matrix = []
    for columns in incidences:
        row = [0] * len(supports) + [4]
        for i in columns:
            row[i] = 1
        matrix.append(row)
    pivots = []
    free = []
    for column in range(len(supports)):
        row_index = len(pivots)
        source = next((i for i in range(row_index, len(matrix)) if matrix[i][column]), None)
        if source is None:
            free.append(column)
            continue
        matrix[row_index], matrix[source] = matrix[source], matrix[row_index]
        inverse = pow(matrix[row_index][column], -1, PRIME)
        pivot = matrix[row_index] = [entry * inverse % PRIME for entry in matrix[row_index]]
        for i, row in enumerate(matrix):
            if i != row_index and row[column]:
                multiple = row[column]
                matrix[i] = [(entry - multiple * term) % PRIME for entry, term in zip(row, pivot)]
        pivots.append(column)
    if any(row[-1] for row in matrix[len(pivots):]):
        return []

    # Every projected count and constrained sum is below PRIME, so congruence is equality.
    expressions = [tuple(row[column] for column in free) for row in matrix[:len(pivots)]]
    residues = [row[-1] for row in matrix[:len(pivots)]]
    ranges = [set(range(lower[pivot], upper[pivot] + 1)) for pivot in pivots]
    for subset, minimum, maximum in sums:
        selected = set(subset)
        baseline = sum(lower[i] for i in selected)
        limit = sum(upper[i] for i in selected)
        max_value = min(maximum, limit)
        min_value = max(minimum, baseline)
        if min_value > max_value:
            return []
        if min_value == baseline and max_value == limit:
            continue
        terms = [row for i, row in zip(pivots, matrix) if i in selected]
        expressions.append(tuple((sum(row[column] for row in terms) - (column in selected)) % PRIME
                                 for column in free))
        residues.append(sum(row[-1] for row in terms) % PRIME)
        ranges.append(set(range(min_value, max_value + 1)))
    free_coefficients = [tuple(row[depth] for row in expressions) for depth in range(len(free))]
    suffix = [None] * (len(free) + 1)
    suffix[-1] = ranges
    for depth in range(len(free) - 1, -1, -1):
        suffix[depth] = [{(residue + value * coefficient) % PRIME for residue in allowed
                          for value in range(lower[free[depth]], upper[free[depth]] + 1)}
                         for coefficient, allowed in zip(free_coefficients[depth], suffix[depth + 1])]

    def complete(depth, residues, selected):
        if depth == len(free):
            vector = [0] * len(supports)
            for column, value in zip(pivots, residues):
                vector[column] = value
            for column, value in zip(free, selected):
                vector[column] = value
            yield tuple(vector)
            return
        for value in range(lower[free[depth]], upper[free[depth]] + 1):
            remain = tuple((residue - value * coefficient) % PRIME
                           for residue, coefficient in zip(residues, free_coefficients[depth]))
            if all(r in allowed for r, allowed in zip(remain, suffix[depth + 1])):
                yield from complete(depth + 1, remain, (*selected, value))

    if any(r not in allowed for r, allowed in zip(residues, suffix[0])):
        return []
    return list(complete(0, tuple(residues), ()))


def compatible_profiles(supports, table, fixed=None, *, arc_domains=False):
    compatible = {}

    def masks_for(source, target, shared):
        bounds = []
        for source_column, target_column in shared:
            equal = [0] * 5
            for index, profile in enumerate(target):
                equal[profile[target_column]] |= 1 << index
            at_most = [equal[0]]
            for mask in equal[1:]:
                at_most.append(at_most[-1] | mask)
            bounds.append((source_column, at_most))
        masks = []
        for row in source:
            mask = (1 << len(target)) - 1
            for column, at_most in bounds:
                mask &= at_most[4 - row[column]]
                if not mask:
                    break
            masks.append(mask)
        return masks

    for left, right in combinations(range(len(supports)), 2):
        positions = {quad: i for i, quad in enumerate(supports[right])}
        shared = [(i, positions[quad]) for i, quad in enumerate(supports[left]) if quad in positions]
        # Two owners must use disjoint projections to the common pair of tail groups.
        compatible[left, right] = masks_for(table[left], table[right], shared)
        compatible[right, left] = masks_for(table[right], table[left], [(j, i) for i, j in shared])
    used_profiles = [0] * len(table)

    def count_choices(domains):
        group = min(domains, key=lambda i: domains[i].bit_count())
        domain = domains[group]
        if len(domains) == 1:
            used_profiles[group] |= domain
            return domain.bit_count()
        total = 0
        while domain:
            bit = domain & -domain
            profile = bit.bit_length() - 1
            domain ^= bit
            narrowed = {other: options & compatible[group, other][profile]
                        for other, options in domains.items() if other != group}
            if all(narrowed.values()):
                count = count_choices(narrowed)
                if count:
                    used_profiles[group] |= bit
                    total += count
        return total

    domains = {i: (1 << len(row)) - 1 for i, row in enumerate(table)}
    if fixed is not None:
        group, profile = fixed
        if not 0 <= profile < len(table[group]):
            raise ValueError("profile index outside this group's table")
        domains[group] = 1 << profile
    if arc_domains:
        # Keep every value that still has a witness in each other owner's domain.
        while True:
            pruned = {}
            for group, options in domains.items():
                retained = 0
                while options:
                    bit = options & -options
                    options ^= bit
                    profile = bit.bit_length() - 1
                    if all(options & compatible[group, other][profile]
                           for other, options in domains.items() if other != group):
                        retained |= bit
                pruned[group] = retained
            if pruned == domains:
                break
            domains = pruned
        used_profiles = list(domains.values())
        count = None
    else:
        count = count_choices(domains)
    profiles = [[i for i in range(len(table[g])) if bits & (1 << i)]
                for g, bits in enumerate(used_profiles)]
    return compatible, count, profiles


def write_projection_formula(base, owners, free, output, *, fixed_profile=None, phase_ties=False,
                             compact=False, quotient_rows=False, triple_cuts=0, require_changed=False):
    tails = write_formula(base, owners, free, output, normalize_frozen_tail=True, quotient_rows=quotient_rows,
                          triple_cuts=triple_cuts)
    lines = output.read_text().splitlines()
    variables, clauses = map(int, lines[0].split()[2:])
    supports = [[quad for candidate, quad in tails if candidate == owner] for owner in free]
    table = [projected_multiplicities(owner, quads) for owner, quads in zip(free, supports)]
    fixed = None if fixed_profile is None else (free.index(fixed_profile[0]), fixed_profile[1])
    if require_changed:
        if fixed is not None:
            group, index = fixed
            if not 0 <= index < len(table[group]):
                raise ValueError("profile index outside this group's table")
            chosen = table[group][index]
        for group, (owner, quads) in enumerate(zip(free, supports)):
            original = tuple(4 if owners.get(quad) == owner else 0 for quad in quads)
            table[group] = [profile for profile in table[group] if profile != original]
        if fixed is not None:
            group = fixed[0]
            if chosen in table[group]:
                fixed = (group, table[group].index(chosen))
            else:
                table[group] = []
                fixed = None
    compatible, compatible_count, profiles = compatible_profiles(supports, table, fixed, arc_domains=compact)
    extra = []
    selected = {}
    states = {}
    for index, (owner, quads) in enumerate(zip(free, supports)):
        selection = {}
        for profile in profiles[index]:
            variables += 1
            selection[profile] = variables
            selected[index, profile] = variables
        extra.append(tuple(selection.values()))
        if compact and len(selection) > 2:
            ordered = list(selection.values())
            previous = None
            for variable in ordered[:-1]:
                variables += 1
                extra.append((-variable, variables))
                if previous is not None:
                    extra.extend(((-previous, variables), (-variable, -previous)))
                previous = variables
            extra.append((-ordered[-1], -previous))
        else:
            extra.extend((-a, -b) for a, b in combinations(selection.values(), 2))
        for column, quad in enumerate(quads):
            counts = sorted({table[index][profile][column] for profile in profiles[index]})
            options = tails[owner, quad]
            count_states = {}
            for count in counts:
                guard = ()
                if len(counts) > 1:
                    variables += 1
                    count_states[count] = variables
                    guard = (-variables,)
                extra.extend((*guard, *choice) for choice in combinations(options, len(options) - count + 1))
                extra.extend((*guard, *(-variable for variable in choice))
                             for choice in combinations(options, count + 1))
                if phase_ties and count == 3:
                    # Antipodal cube vertices exclude every third tail.
                    extra.extend((*guard, -options[i], -options[i ^ 7]) for i in range(4))
                if phase_ties and count == 4:
                    for tail_index, variable in enumerate(options[1:], 1):
                        matching = variable if tail_index.bit_count() % 2 == 0 else -variable
                        extra.append((*guard, -options[0], matching))
                        extra.append((*guard, options[0], -matching))
            if len(counts) > 1:
                extra.append(tuple(count_states.values()))
                extra.extend((-variable, count_states[table[index][profile][column]])
                             for profile, variable in selection.items())
            states[owner, quad] = [(count, count_states.get(count)) for count in counts]
    for left, right in combinations(range(len(free)), 2):
        if compact:
            first, second = free[left], free[right]
            for quad in sorted(set(supports[left]) & set(supports[right])):
                for (a, av), (b, bv) in product(states[first, quad], states[second, quad]):
                    if a + b > 4:
                        extra.append(tuple(-variable for variable in (av, bv) if variable is not None))
        else:
            good = compatible[left, right]
            extra.extend((-selected[left, a], -selected[right, b]) for a, b in product(profiles[left], profiles[right])
                         if not good[a] & (1 << b))
    if quotient_rows and len(free) == 4 and all((owner, free) in states for owner in free):
        # Three tails use six vertices of one parity half; other owners' edges cross it.
        for owner in free:
            counts = [dict(states[other, free]) for other in free]
            forbidden = [3 if other == owner else 1 for other in free]
            if all(count in options for count, options in zip(forbidden, counts)):
                extra.append(tuple(-options[count] for count, options in zip(forbidden, counts)
                                   if options[count] is not None))
    with output.open("w") as file:
        print("p cnf", variables, clauses + len(extra), file=file)
        for line in lines[1:]:
            print(line, file=file)
        for clause in extra:
            print(*clause, 0, file=file)
    print(free, [len(row) for row in table], compatible_count, list(map(len, profiles)), variables, clauses + len(extra))
    return compatible_count, tuple(map(tuple, profiles))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scaffold", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("groups", nargs="+", type=int, choices=GROUPS)
    parser.add_argument("--profile", nargs=2, type=int, metavar=("GROUP", "INDEX"),
                        help="fix one group's zero-based projected profile index")
    parser.add_argument("--phase-ties", action="store_true",
                        help="also enforce the parity relations for three or four tails")
    parser.add_argument("--compact", action="store_true",
                        help="encode profile compatibility using per-support count states")
    parser.add_argument("--quotient-rows", action="store_true",
                        help="combine complementary frozen rows and group long exact-cover rows")
    parser.add_argument("--triple-cuts", type=int, default=0, choices=range(121),
                        help="enforce the degree of one concrete triple on each of this many supports")
    parser.add_argument("--require-changed", action="store_true",
                        help="exclude each free owner's original projected profile")
    args = parser.parse_args()
    free = tuple(sorted(args.groups))
    if len(free) not in (3, 4) or len(set(free)) != len(free):
        parser.error("supply three or four distinct group labels")
    if args.profile is not None and args.profile[0] not in free:
        parser.error("the selected profile's group must be free")
    base, owners = read_scaffold(args.scaffold)
    write_projection_formula(base, owners, free, args.output, fixed_profile=args.profile,
                             phase_ties=args.phase_ties, compact=args.compact, quotient_rows=args.quotient_rows,
                             triple_cuts=args.triple_cuts, require_changed=args.require_changed)


if __name__ == "__main__":
    main()
