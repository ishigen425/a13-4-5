"""Generate exact high-point join inputs for a unique degree-51 codeword link."""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

from a13_octahedron_extension import OLD, point_orbit, representatives
from a13_orbit_packing import mask


SIZE127_BRANCHES = {
    (0, 0): (0,),
    (0, 2): (0,),
    (1, 0): (0,),
    (2, 0): (2,),
    (2, 1): (2, 8),
    (2, 2): (2,),
    (2, 3): (2,),
    (3, 1): (0,),
    (3, 6): (0,),
}


def point_orbits(quads, internal):
    remaining = set(OLD)
    orbits = []
    while remaining:
        orbit = point_orbit(quads, internal, min(remaining))
        if not orbit or not set(orbit) <= remaining:
            raise ValueError("the point orbits must partition the twelve old points")
        orbits.append(orbit)
        remaining.difference_update(orbit)
    return orbits


def required_orbit_cover(size):
    degree_sum = 5 * (size - 51)
    if size >= 126:
        # Above 31, each old point contributes one additional incidence.
        high = degree_sum - 12 * 31
    else:
        # Above 30, each old point contributes at most two.
        high = (degree_sum - 12 * 30 + 1) // 2
    return 12 - high + 1


def choose_points(quads, internal, case, size):
    cover = required_orbit_cover(size)
    if size == 127:
        points = SIZE127_BRANCHES.get((internal, case), ())
    else:
        orbits = sorted(point_orbits(quads, internal), key=lambda orbit: (-len(orbit), orbit))
        points = []
        used = 0
        for orbit in orbits:
            points.append(orbit[0])
            used += len(orbit)
            if used >= cover:
                break
    orbits = tuple(point_orbit(quads, internal, point) for point in points)
    if points and len(set().union(*orbits)) < cover:
        raise ValueError("high-point branches do not cover all possible configurations")
    return tuple(zip(points, orbits))


def join_input(quads, internal, case):
    """List pair caps and the complete old pentad family in a fixed search order."""
    quad_masks = tuple(mask(quad) for quad in quads)
    candidates = sorted(block for block in map(mask, combinations(OLD, 5))
                        if all(block & q != q for q in quad_masks))
    assert len(candidates) == 384
    Random(11 + 17 * internal + case).shuffle(candidates)
    rooted = Counter(pair for quad in quads for pair in combinations(quad, 2))
    caps = tuple(17 - rooted[pair] for pair in combinations(OLD, 2))
    return " ".join(map(str, (len(candidates), *caps, *candidates))) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--size", type=int, choices=range(124, 128), default=127)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    for internal in range(4):
        for case, quads in enumerate(representatives(internal)):
            branches = choose_points(quads, internal, case, args.size)
            if not branches:
                continue
            path = args.directory / f"k{internal}-case{case}.in"
            path.write_text(join_input(quads, internal, case), encoding="ascii")
            for point, orbit in branches:
                print(internal, case, point, ",".join(map(str, orbit)), path)


if __name__ == "__main__":
    main()
