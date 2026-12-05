"""Generate extensions of the catalogue of maximal degree-49 links."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from random import Random

from a13_degree50_join import PENTADS, POINTS, QUADS, TRIPLES, faces, point_orbits
from a13_high_link_reduce import action, automorphisms


def distinguished_points(link, leave, upper, target, automorphisms_by_leave):
    if target == 125:
        yield min(POINTS, key=lambda p: (-upper[p], p)), 0
        return

    key = tuple(sorted(leave))
    if key not in automorphisms_by_leave:
        automorphisms_by_leave[key] = automorphisms(leave)
    autos = [p for p in automorphisms_by_leave[key] if {action(w, p) for w in link} == link]
    orbits = point_orbits(set(POINTS), autos)
    orbits.sort(key=lambda item: (-len(item[1]), -upper[item[0]], item[0]))
    earlier = 0
    for point, orbit in orbits:
        yield point, earlier
        earlier |= sum(1 << other for other in orbit)
        if earlier.bit_count() >= 6:
            return


def required_four_faces(link):
    """Faces that must be covered to prevent a one-to-two augmentation."""
    owner = {triple: word for word in link for triple in faces(word)}
    groups = {word: [] for word in link}
    for quad in QUADS - link:
        blockers = {owner[t] for t in faces(quad) if t in owner}
        if len(blockers) == 1:
            groups[next(iter(blockers))].append(quad)
    return sorted(quad for words in groups.values() for quad in words
                  if any((quad & other).bit_count() <= 2 for other in words))


def plan(catalogue, work, target):
    automorphisms_by_leave = {}
    for case, row in enumerate(catalogue.read_text().splitlines()):
        link = set(map(int, row.split()))
        covered = set().union(*(faces(w) for w in link))
        leave = TRIPLES - covered
        if (len(link) != 49 or not link <= QUADS or len(covered) != 196
                or any(faces(w) <= leave for w in QUADS)):
            raise ValueError(f"invalid maximal degree-49 link on line {case + 1}")

        pair_caps = [12 if not any(w >> i & w >> j & 1 for w in leave) else 13
                     for i, j in combinations(POINTS, 2)]
        upper = [48 - sum(w >> i & 1 for w in link) for i in POINTS]
        admissible = sorted(w for w in PENTADS if faces(w).isdisjoint(link))
        Random(197 + case).shuffle(admissible)
        assert len(admissible) == 400 and sum(upper) == 380
        required = required_four_faces(link) if target == 124 else []

        for point, earlier in distinguished_points(link, leave, upper, target, automorphisms_by_leave):
            flag = 1 << point
            common = {w ^ flag for w in link if w & flag}
            additions = sorted(w for w in PENTADS if w & flag and all(w & t != t for t in common))
            if target == 124:
                additions.extend(sorted(w | (1 << 12) for w in QUADS if w & flag and
                                        all(not (t & flag) or t in leave for t in faces(w))))
            body = [400, *upper, *pair_caps, *admissible, len(additions), *additions]
            if target == 124:
                pair_minima = [0 if other == point else 13 - sum(t >> other & 1 for t in common)
                               for other in POINTS]
                body.extend([*pair_minima, len(required), *required, earlier])
            stem = f"case-{case}" if target == 125 else f"case-{case}-q{point}"
            (work / f"{stem}.in").write_text(" ".join(map(str, body)) + "\n")
            print(case, point, upper[point], flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--target", type=int, choices=(124, 125), default=125)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    plan(args.catalogue, args.directory, args.target)


if __name__ == "__main__":
    main()
