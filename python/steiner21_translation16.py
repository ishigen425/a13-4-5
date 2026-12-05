"""Check the three translation-invariant complement cases on sixteen points."""

import argparse
from collections import defaultdict
from functools import reduce
from itertools import combinations, permutations
from operator import xor
from pathlib import Path

from steiner21_certificate import masks, points


POINTS = range(16)
ACTIVE = (1, 2, 4, 8, 15)
ANCHORS = (936, 2760, 6016)


def translated(block, offset):
    return sum(1 << (point ^ offset) for point in points(block))


def circuits():
    return [sum(1 << point for point in row) for row in combinations(range(1, 16), 5)
            if reduce(xor, row) == 0]


def directions(block):
    return {x ^ y for x, y in combinations(points(block), 2)}


def seed_classes(blocks):
    possible = set(blocks)
    seen = set()
    seeds = []
    for block in sorted(blocks):
        if block in seen:
            continue
        orbit = set()
        for order in permutations(ACTIVE):
            image = [reduce(xor, (order[i] for i in range(4) if x >> i & 1), 0)
                     for x in points(block)]
            orbit.add(sum(1 << point for point in image))
        if not orbit <= possible:
            raise ValueError("a coordinate change left the circuit list")
        seen.update(orbit)
        if len(directions(block).intersection(ACTIVE)) >= 4:
            seeds.append(block)
    return tuple(seeds)


def count_thresholds(clauses, variables, row, cap):
    """Return literals for the first `cap` unary thresholds of the row."""
    def thresholds(literals):
        nonlocal variables
        if len(literals) <= 1:
            return literals
        middle = len(literals) // 2
        left, right = thresholds(literals[:middle]), thresholds(literals[middle:])
        width = min(cap, len(left) + len(right))
        output = list(range(variables + 1, variables + width + 1))
        variables += width
        for i in range(len(left) + 1):
            for j in range(len(right) + 1):
                if i + j:
                    antecedent = (*((-left[i - 1],) if i else ()),
                                  *((-right[j - 1],) if j else ()))
                    clauses.append((*antecedent, output[min(i + j, width) - 1]))
                if i + j < width:
                    following = (*left[i:i + 1], *right[j:j + 1])
                    clauses.append((*following, -output[i + j]))
        return output

    output = thresholds(row)
    return variables, output


def exact_count(clauses, variables, row, target):
    """Constrain a count by merging unary thresholds through target plus one."""
    if not 0 <= target <= len(row):
        clauses.append(())
        return variables
    if target == 0:
        clauses.extend((-literal,) for literal in row)
        return variables
    variables, output = count_thresholds(clauses, variables, row, target + 1)
    clauses.append((output[target - 1],))
    if len(output) > target:
        clauses.append((-output[target],))
    return variables


def formula(anchor):
    blocks = circuits()
    if len(blocks) != 168 or seed_classes(blocks) != ANCHORS:
        raise ValueError("unexpected circuit orbit classification")
    at_face = defaultdict(list)
    at_direction = defaultdict(list)
    for i, block in enumerate(blocks, 1):
        faces = {min(translated(face, t) for t in POINTS)
                 for face in masks(4, points(block))}
        differences = directions(block)
        if len(faces) != 5 or len(differences) != 10:
            raise ValueError("the circuit repeats a face or pair direction")
        for face in sorted(faces):
            at_face[face].append(i)
        for difference in sorted(differences):
            at_direction[difference].append(i)
    if len(at_face) != 105 or len(at_direction) != 15:
        raise ValueError("unexpected orbit counts")
    clauses = [(-a, -b) for row in at_face.values() for a, b in combinations(row, 2)]
    variables = exact_count(clauses, len(blocks), list(range(1, len(blocks) + 1)), 16)
    for difference, row in at_direction.items():
        variables = exact_count(clauses, variables, row, 10 if difference in ACTIVE else 11)
    clauses.append((blocks.index(anchor) + 1,))
    return variables, clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("anchor", type=int, choices=ANCHORS)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    variables, clauses = formula(args.anchor)
    with args.output.open("w") as stream:
        print(f"p cnf {variables} {len(clauses)}", file=stream)
        for clause in clauses:
            print(*clause, 0, file=stream)
    print(f"{variables} variables, {len(clauses)} clauses")


if __name__ == "__main__":
    main()
