"""Enumerate projected owner patterns and encode a free-phase completion."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path

from steiner21_doubled_owners import GROUPS, read_scaffold

QUADS = tuple(combinations(GROUPS, 4))
OTHER_GROUPS = GROUPS[1:]


def disjoint_triple_systems(base, owner=0):
    others = tuple(group for group in GROUPS if group != owner)
    derived = {tuple(group for group in quad if group != owner) for quad in base if owner in quad}
    pairs = {pair: 1 << i for i, pair in enumerate(combinations(others, 2))}
    triples = tuple(tri for tri in combinations(others, 3) if tri not in derived)
    masks = tuple(sum(pairs[pair] for pair in combinations(tri, 2)) for tri in triples)
    containing = {bit: tuple(i for i, mask in enumerate(masks) if mask & bit) for bit in pairs.values()}

    def enumerate_covers(missing, selected):
        if not missing:
            yield tuple(sorted(triples[i] for i in selected))
            return
        choices = None
        for bit in containing:
            if not missing & bit:
                continue
            allowed = [i for i in containing[bit] if masks[i] & missing == masks[i]]
            if choices is None or len(allowed) < len(choices):
                choices = allowed
            if len(choices) <= 1:
                break
        for i in choices:
            yield from enumerate_covers(missing ^ masks[i], (*selected, i))

    return sorted(enumerate_covers(sum(pairs.values()), ()))


def image(block, mapping):
    return tuple(sorted(mapping[g] for g in block))


def group_maps(base):
    blocks = sorted(base)

    def fixing_image(target):
        for others in permutations(g for g in GROUPS if g != target):
            mapping = (target, *others)
            if all(image(block, mapping) in base for block in blocks):
                yield mapping

    stabilizer = tuple(fixing_image(0))
    transports = [(0, *OTHER_GROUPS), *(next(fixing_image(g)) for g in OTHER_GROUPS)]
    return stabilizer, transports


def classify(systems, stabilizer):
    unseen = set(systems)
    orbits = []
    while unseen:
        representative = min(unseen)
        orbit = {tuple(sorted(image(tri, mapping) for tri in representative)) for mapping in stabilizer}
        if not orbit <= unseen:
            raise ValueError("local triple systems are not closed under the stabilizer")
        unseen -= orbit
        orbits.append(orbit)
    return sorted(orbits, key=lambda orbit: (len(orbit), min(orbit)))


def nearby_patterns(systems, transports, original, maximum, *, minimum=0, maximum_removed=None):
    quad_bits = {quad: 1 << i for i, quad in enumerate(QUADS)}
    choices = [sorted(sum(quad_bits[image((0, *tri), mapping)] for tri in system)
                      for system in systems) for mapping in transports]
    reference = tuple(sum(quad_bits[quad] for quad in original if original[quad] == g) for g in GROUPS)
    used_quads = sum(reference)
    selected = list(reference)

    def complete(rows, used, remaining):
        if not rows:
            yield tuple(selected)
            return
        owner, alternatives = rows[0]
        minimum_rest = sum(min(distance for distance, _ in options) for _, options in rows[1:])
        for distance, mask in alternatives:
            if distance + minimum_rest <= remaining and mask & used == 0:
                selected[owner] = mask
                yield from complete(rows[1:], used | mask, remaining - distance)
        selected[owner] = reference[owner]

    if minimum == 0:
        yield reference
    budget = len(original) if maximum_removed is None else maximum_removed
    for size in range(max(minimum, 1), maximum + 1):
        for replaced in combinations(GROUPS, size):
            used = used_quads ^ sum(reference[g] for g in replaced)
            rows = [(g, [((reference[g] & ~mask).bit_count(), mask)
                         for mask in choices[g] if mask & used == 0 and mask != reference[g]])
                    for g in replaced]
            if any(not options for _, options in rows):
                continue
            rows.sort(key=lambda row: len(row[1]))
            yield from complete(rows, used, budget)


def gauge_clauses(phases):
    basis = {}
    for quad, variable in phases.items():
        vector = sum(1 << g for g in quad)
        while vector:
            pivot = vector.bit_length()
            if pivot not in basis:
                basis[pivot] = vector
                yield (-variable,)
                break
            vector ^= basis[pivot]


def formula(base, fixed_at_zero, forbidden, patterns):
    choices = {}
    tails = {}
    phases = {}
    links = defaultdict(list)
    clauses = []
    variables = 0

    def exactly_one(row):
        clauses.append(tuple(row))
        clauses.extend((-left, -right) for left, right in combinations(row, 2))

    for quad in QUADS:
        if quad in base:
            variables += 1
            phases[quad] = variables
            continue
        for owner in quad:
            variable = choices[owner, quad] = variables + 1
            even, odd = variables + 2, variables + 3
            variables += 3
            tails[owner, quad, 0], tails[owner, quad, 1] = even, odd
            clauses.extend(((-variable, even, odd), (-even, variable), (-odd, variable), (-even, -odd)))
            if owner == 0 and fixed_at_zero:
                clauses.append((variable if quad in fixed_at_zero else -variable,))
            for pair in combinations([g for g in quad if g != owner], 2):
                links[owner, pair].append(variable)
        clauses.extend((-choices[left, quad], -choices[right, quad]) for left, right in combinations(quad, 2))
    for row in links.values():
        exactly_one(row)
    for owner, quads in sorted(forbidden):
        clauses.append(tuple(-choices[owner, quad] for quad in quads))

    clauses.extend(gauge_clauses(phases))
    faces = {}
    for quad in QUADS:
        for bits in product((0, 1), repeat=4):
            parity = sum(bits) % 2
            if quad in base:
                variable = phases[quad]
                row = [variable if parity else -variable]
            else:
                row = [tails[g, quad, (parity - bit) % 2] for g, bit in zip(quad, bits)]
            faces[tuple(2 * g + bit for g, bit in zip(quad, bits))] = row
    for support in combinations(GROUPS, 5):
        for bits in product((0, 1), repeat=5):
            block = tuple(2 * g + bit for g, bit in zip(support, bits))
            variables += 1
            for face in combinations(block, 4):
                faces[face].append(variables)
    for row in faces.values():
        exactly_one(row)

    if patterns:
        cases = []
        occurrences = defaultdict(list)
        for pattern in patterns:
            variables += 1
            cases.append(variables)
            for i, quad in enumerate(QUADS):
                for owner in quad:
                    if pattern[owner] >> i & 1:
                        variable = choices[owner, quad]
                        occurrences[variable].append(variables)
                        clauses.append((-variables, variable))
        for variable in choices.values():
            support = occurrences[variable]
            if len(support) == len(cases):
                clauses.append((variable,))
            else:
                clauses.append((-variable, *support))
        clauses.append(tuple(cases))
    return variables, clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scaffold", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--orbit", choices=("48", "144"))
    parser.add_argument("--maximum-changed", type=int, choices=range(7))
    args = parser.parse_args()
    if (args.orbit is None) == (args.maximum_changed is None):
        parser.error("select either --orbit or --maximum-changed")
    base, original = read_scaffold(args.scaffold)
    systems = disjoint_triple_systems(base)
    stabilizer, transports = group_maps(base)
    orbits = classify(systems, stabilizer)
    if len(systems) != 192 or len(stabilizer) != 144 or [len(orbit) for orbit in orbits] != [48, 144]:
        raise ValueError("unexpected projected owner classification")
    print("192 choices at a group, with stabilizer orbit sizes 48 and 144.")
    forbidden = set()
    if args.orbit is not None:
        selected_orbit = 0 if args.orbit == "48" else 1
        fixed_at_zero = {(0, *tri) for tri in min(orbits[selected_orbit])}
        if args.orbit == "144":
            forbidden = {(owner, tuple(sorted(image((0, *tri), mapping) for tri in system)))
                         for owner, mapping in enumerate(transports) if owner != 0 for system in orbits[0]}
        patterns = []
    else:
        fixed_at_zero = set()
        patterns = list(nearby_patterns(systems, transports, original, args.maximum_changed))
        counts = Counter()
        distances = {}
        for pattern in patterns:
            changes = sum(left != right for left, right in zip(patterns[0], pattern))
            removed = sum((left & ~right).bit_count() for left, right in zip(patterns[0], pattern))
            counts[changes] += 1
            distances[changes] = min(removed, distances.get(changes, removed))
        system_sets = [frozenset(triples) for triples in systems]
        min_local_change = min(len(left - right) for left, right in combinations(system_sets, 2))
        print("Counts by changed groups", sorted(counts.items()))
        print("Minimum choices removed by changed groups", sorted(distances.items()))
        print(f"At least {min_local_change} choices are removed whenever a local triple system changes.")
    variables, clauses = formula(base, fixed_at_zero, forbidden, patterns)
    with args.output.open("w") as output:
        print("p cnf", variables, len(clauses), file=output)
        for clause in clauses:
            print(*clause, 0, file=output)
    print(f"{variables} variables and {len(clauses)} clauses")


if __name__ == "__main__":
    main()
