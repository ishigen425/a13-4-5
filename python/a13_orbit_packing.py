"""Encode distance-four constant-weight codes on thirteen points with a prescribed symmetry."""

import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from steiner21_doubled_projected_cut_sat import Formula
from steiner21_translation16 import count_thresholds


POINTS = range(13)
CYCLE_TYPES = ((2, 2, 2, 2), (2,) * 5, (2,) * 6, (3, 3), (3, 3, 3),
               (3, 3, 3, 3), (4, 4, 4), (5, 5), (6, 6))


def mask(points):
    return sum(1 << point for point in points)


def members(word):
    return [point for point in POINTS if word >> point & 1]


def orbit_partition(size, permutation):
    pending = {mask(points) for points in combinations(POINTS, size)}
    while pending:
        first = min(pending)
        orbit = [first]
        word = mask(permutation[point] for point in members(first))
        while word != first:
            orbit.append(word)
            word = mask(permutation[point] for point in members(word))
        pending.difference_update(orbit)
        yield orbit


def formula(cycle_type, bound):
    permutation = list(POINTS)
    start = 0
    for length in cycle_type:
        for offset in range(length):
            permutation[start + offset] = start + (offset + 1) % length
        start += length
    face_orbits = orbit_partition(4, permutation)
    face_indices = {face: i for i, orbit in enumerate(face_orbits) for face in orbit}
    result = Formula()
    candidates = []
    rows = defaultdict(list)
    count_literals = []
    for orbit in orbit_partition(5, permutation):
        shadow = {mask(points) for block in orbit for points in combinations(members(block), 4)}
        if len(shadow) != 5 * len(orbit):
            continue
        variable = result.variable()
        candidates.append(orbit)
        count_literals.extend([variable] * len(orbit))
        for row in sorted({face_indices[face] for face in shadow}):
            rows[row].append(variable)
    for choices in rows.values():
        if len(choices) > 1:
            result.exactly_one([result.variable(), *choices])
    if len(count_literals) < bound:
        result.add()
    else:
        result.variables, thresholds = count_thresholds(
            result.clauses, result.variables, count_literals, bound)
        result.add(thresholds[-1])
    return result, candidates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=range(len(CYCLE_TYPES)))
    parser.add_argument("output", type=Path)
    parser.add_argument("--bound", type=int, default=124, choices=range(1, 130))
    args = parser.parse_args()
    result, candidates = formula(CYCLE_TYPES[args.case], args.bound)
    result.write(args.output)
    print(f"{len(candidates)} eligible orbits, {result.variables} variables, {len(result.clauses)} clauses")


if __name__ == "__main__":
    main()
