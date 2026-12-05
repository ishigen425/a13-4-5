"""Search all changes through one point of the published 123-word code."""

import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from a13_orbit_packing import POINTS, mask, members
from steiner21_doubled_projected_cut_sat import Formula
from steiner21_translation16 import exact_count


# Brouwer's catalog, https://aeb.win.tue.nl/codes/cwc/d4/a13.4.5.123H
REFERENCE = """
1113003700AB0171039104B1051505230C13058911A11823123108390B21062514290C0D
1A090619044B07410E810983030B0147012D100F1099114913051D01145118150C6108A5
106502E118C100D300CD02550287148516031134118A12C815601E10141C170804E81590
16A01644184C12941B80121A1432054C189213221A061942122C10A610F0013A019601D8
01E2024E027802B2031C036403A8049A106A0C46042E05A40616068C06D007300782081E
087208CA09260954098C09B00A2A0A340A980AC40B481C0A0C5804740C940CA205520D28
0DC00F040662135000BC10561C24150611C41A6018A819180B1214C20A43
"""


def boundary(block):
    return tuple(block ^ (1 << p) for p in members(block))


def published_code():
    data = "".join(REFERENCE.split())
    code = tuple(sorted(int(data[i:i + 4], 16) for i in range(0, len(data), 4)))
    assert len(code) == 123 and all(0 < b < 1 << 13 and b.bit_count() == 5 for b in code)
    assert len({face for b in code for face in boundary(b)}) == 615
    return code


def formula(point, target):
    frozen = [block for block in published_code() if not block >> point & 1]
    used = {face for block in frozen for face in boundary(block)}
    model = Formula()
    covering = defaultdict(list)
    candidates = []
    for old in combinations(POINTS, 5):
        block = mask(old)
        if not block >> point & 1 or not used.isdisjoint(boundary(block)):
            continue
        variable = model.variable()
        candidates.append(block)
        for face in boundary(block):
            covering[face].append(variable)
    for choices in covering.values():
        for x, y in combinations(choices, 2):
            model.add(-x, -y)
    model.variables = exact_count(model.clauses, model.variables,
                                  list(range(2, len(candidates) + 2)), target - len(frozen))
    return model, frozen, candidates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("point", type=int, choices=POINTS)
    parser.add_argument("output", type=Path)
    parser.add_argument("--target", type=int, default=124)
    args = parser.parse_args()
    model, frozen, candidates = formula(args.point, args.target)
    model.write(args.output)
    print(f"{len(frozen)} frozen words, {len(candidates)} choices and {len(model.clauses)} clauses")


if __name__ == "__main__":
    main()
