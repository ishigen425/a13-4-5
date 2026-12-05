"""Regenerate exact-cover formulas for the 37 degree-50 triangle leaves."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from a13_degree50_leaves import masks, points


def boundary(block):
    return [block ^ (1 << i) for i in points(block)]


def formula(leave):
    unfilled = set(masks(3)) - set(leave)
    options = [q for q in masks(4) if all(t in unfilled for t in boundary(q))]
    rows = {t: [] for t in unfilled}
    for i, q in enumerate(options, 1):
        for t in boundary(q):
            rows[t].append(i)
    clauses = []
    for t in sorted(rows):
        row = rows[t]
        clauses.append(tuple(row))
        clauses.extend((-a, -b) for a, b in combinations(row, 2))
    return len(options), clauses


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = Path(__file__).parent / "a13_witnesses" / "degree50-leaves.txt"
    for line in data.read_text().splitlines():
        label, *raw = line.split()
        variables, clauses = formula(list(map(int, raw)))
        with (args.output / f"{label}.cnf").open("w") as file:
            print(f"p cnf {variables} {len(clauses)}", file=file)
            for clause in clauses:
                print(*clause, 0, file=file)


if __name__ == "__main__":
    main()
