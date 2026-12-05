"""Verify a doubled scaffold and model all phases of its fixed group supports."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path

from steiner21_certificate import points
from steiner21_check import verify_blocks

GROUPS = tuple(range(10))
APEX = 20


def read_scaffold(path):
    masks = [int(line) for line in path.read_text().splitlines() if line.strip()]
    verify_blocks(masks, "packing")
    blocks = [tuple(points(mask)) for mask in masks]
    doubled = [block[:-1] for block in blocks if block[-1] == APEX]
    packing = [block for block in blocks if block[-1] != APEX]
    if (len(doubled), len(packing)) != (285, 480):
        raise ValueError("expected 285 doubled blocks and 480 full-pair blocks")

    double_pairs = set()
    base_patterns = defaultdict(list)
    for block in doubled:
        labels = tuple(p // 2 for p in block)
        if len(set(labels)) == 2 and list(Counter(labels).values()) == [2, 2]:
            double_pairs.add(tuple(sorted(set(labels))))
        elif len(set(labels)) == 4:
            base_patterns[labels].append(sum(p % 2 for p in block) % 2)
        else:
            raise ValueError("incorrect block type in the doubled point link")
    if double_pairs != set(combinations(GROUPS, 2)) or any(patterns != [0] * 8 for patterns in base_patterns.values()):
        raise ValueError("the point link is not an even parity doubling")
    base = set(base_patterns)
    if Counter(t for q in base for t in combinations(q, 3)) != {t: 1 for t in combinations(GROUPS, 3)}:
        raise ValueError("projected point link is not an SQS(10)")

    tail_patterns = defaultdict(list)
    for block in packing:
        frequencies = Counter(p // 2 for p in block)
        repeated = [g for g, count in frequencies.items() if count == 2]
        if len(repeated) != 1:
            raise ValueError("each scaffold block outside the apex must use one full pair")
        owner = repeated[0]
        quad = tuple(sorted(frequencies))
        tail_patterns[quad, owner].append(sum(p % 2 for p in block if p // 2 != owner) % 2)
    owners = {}
    used = Counter()
    for (quad, owner), patterns in tail_patterns.items():
        if quad in base or quad in owners or len(patterns) != 4 or len(set(patterns)) != 1:
            raise ValueError("incorrect full-pair lift on a projected four-set")
        owners[quad] = owner
        used.update((owner, pair) for pair in combinations([p for p in quad if p != owner], 2))
    target = {(g, pair): 1 for g in GROUPS for pair in combinations([p for p in GROUPS if p != g], 2)}
    if used != target:
        raise ValueError("the full-pair projections do not form Steiner triple systems")
    return base, owners


def build_formula(base, owners, output, variable_base):
    rows = {}
    gauge_basis = {}
    clauses = []
    variables = 0
    for quad in combinations(GROUPS, 4):
        if quad in owners or (quad in base and variable_base):
            variables += 1
        if quad in base and variable_base:
            vector = sum(1 << g for g in quad)
            while vector:
                leading = vector.bit_length()
                if leading not in gauge_basis:
                    gauge_basis[leading] = vector
                    # Independent base phases can be set to zero by swapping twin labels.
                    clauses.append((-variables,))
                    break
                vector ^= gauge_basis[leading]
        for bits in product((0, 1), repeat=4):
            if quad in base and not variable_base and sum(bits) % 2 == 0:
                continue
            face = tuple(2 * g + bit for g, bit in zip(quad, bits))
            if quad in owners:
                owner = owners[quad]
                tail_odd = sum(bit for g, bit in zip(quad, bits) if g != owner) % 2
                rows[face] = [variables if tail_odd else -variables]
            elif quad in base and variable_base:
                rows[face] = [variables if sum(bits) % 2 else -variables]
            else:
                rows[face] = []
    for support in combinations(GROUPS, 5):
        for bits in product((0, 1), repeat=5):
            block = tuple(2 * g + bit for g, bit in zip(support, bits))
            facets = tuple(combinations(block, 4))
            if all(face in rows for face in facets):
                variables += 1
                for face in facets:
                    rows[face].append(variables)
    for choices in rows.values():
        clauses.append(tuple(choices))
        clauses.extend((-a, -b) for a, b in combinations(choices, 2))
    with output.open("w") as file:
        print("p cnf", variables, len(clauses), file=file)
        for clause in clauses:
            print(*clause, 0, file=file)
    print(f"{variables} variables, {len(clauses)} clauses, {len(rows)} exact-cover rows")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scaffold", type=Path)
    parser.add_argument("--cnf", type=Path)
    parser.add_argument("--variable-base", action="store_true")
    args = parser.parse_args()
    base, owners = read_scaffold(args.scaffold)
    print(f"Verified 765 blocks, {len(base)} base supports, and {len(owners)} full-pair supports.")
    if args.cnf:
        build_formula(base, owners, args.cnf, args.variable_base)


if __name__ == "__main__":
    main()
