"""Check the 38-word tails and regenerate the two impossibility instances."""

from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path


def is_packing(blocks, weight):
    return (len(set(blocks)) == len(blocks)
            and all(0 < block < 1 << 12 and block.bit_count() == weight for block in blocks)
            and all((a & b).bit_count() <= weight - 2 for a, b in combinations(blocks, 2)))


def formula(entry):
    core, extension, partition = (entry[k] for k in ("core", "extension", "partition"))
    if len(core) != 80 or not is_packing(core, 5):
        raise ValueError("invalid 80-word shortening")
    if len(extension) != 38 or not is_packing(extension, 4):
        raise ValueError("invalid 38-word extension")
    quads = sorted(sum(1 << i for i in q) for q in combinations(range(12), 4))
    allowed = [q for q in quads if all(q & block != q for block in core)]
    if len(allowed) != 95 or not set(extension) <= set(allowed):
        raise ValueError("extension conflicts with the shortening")
    if sorted(q for row in partition for q in row) != allowed:
        raise ValueError("conflict partition must partition all 95 options")
    if not all((a & b).bit_count() == 3 for row in partition for a, b in combinations(row, 2)):
        raise ValueError("a conflict partition row contains compatible options")
    ids = {q: i for i, q in enumerate(allowed, 1)}
    clauses = [(-ids[a], -ids[b]) for a, b in combinations(allowed, 2) if (a & b).bit_count() == 3]
    for missing in combinations(partition, len(partition) - 39 + 1):
        clauses.append(tuple(ids[q] for row in missing for q in row))
    return len(ids), clauses


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = Path(__file__).parent / "a13_witnesses" / "optimal-shortenings.json"
    for label, entry in json.loads(data.read_text()).items():
        variables, clauses = formula(entry)
        with (args.output / f"{label}-extend39.cnf").open("w") as file:
            print(f"p cnf {variables} {len(clauses)}", file=file)
            for clause in clauses:
                print(*clause, 0, file=file)
        print(label, "38-word extension verified")


if __name__ == "__main__":
    main()
