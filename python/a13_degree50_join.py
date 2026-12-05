"""Generate exceptional old-point tasks with a degree-50 link fixed."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

from a13_high_link_reduce import action, automorphisms, support

POINTS = tuple(range(12))


def masks(k):
    return {sum(1 << i for i in t) for t in combinations(POINTS, k)}


TRIPLES, QUADS, PENTADS = (masks(k) for k in (3, 4, 5))


def faces(mask):
    return {mask ^ (1 << i) for i in support(mask)}


def point_orbits(todo, autos):
    result = []
    while todo:
        q = min(todo)
        orbit = {p[q] for p in autos}
        assert orbit <= todo
        todo -= orbit
        result.append((q, orbit))
    return result


def plan(catalogue, work, target=127):
    by_leave = {}
    for case, row in enumerate(catalogue.read_text().splitlines()):
        quads = set(map(int, row.split()))
        faces3 = set().union(*(faces(q) for q in quads))
        assert len(quads) == 50 and len(faces3) == 200
        hole = TRIPLES - faces3
        if any(faces(q) <= hole for q in QUADS):
            continue
        record = tuple(sorted(hole))
        if record not in by_leave:
            by_leave[record] = automorphisms(hole)
        autos = [perm for perm in by_leave[record] if {action(q, perm) for q in quads} == quads]
        assert autos
        root_degree = Counter(v for q in quads for v in support(q))
        todo = {i for i in POINTS if root_degree[i] == 16}
        assert len(todo) == 4
        initially = sorted(w for w in PENTADS if faces(w).isdisjoint(quads))
        assert len(initially) == 392
        Random(719 + case).shuffle(initially)
        caps = [12 if not any(h >> i & h >> j & 1 for h in hole) else 13
                for i, j in combinations(POINTS, 2)]
        orbits = point_orbits(todo, autos)
        if target == 125:
            orbits.sort(key=lambda item: (-len(item[1]), item[0]))
        if target == 124:
            regular = point_orbits({i for i in POINTS if root_degree[i] == 17}, autos)
            regular.sort(key=lambda item: (-len(item[1]), item[0]))
            count = 0
            for q, orbit in regular:
                orbits.append((q, orbit))
                count += len(orbit)
                if count >= 3:
                    break
        represented = 0
        for q, orbit in orbits:
            regular = root_degree[q] == 17
            flag = 1 << q
            both = {Q ^ flag for Q in quads if Q & flag}
            dom = sorted(p for p in PENTADS if p & flag and all(p & t != t for t in both))
            assert len(dom) == (194 if regular else 202)
            caps_degree = [(49 if target == 127 else 48) - root_degree[i] for i in POINTS]
            minima = []
            if target == 124:
                if regular:
                    caps_degree = [31] * len(POINTS)
                dom += sorted(Q | 1 << 12 for Q in QUADS if Q & flag and
                              all(not t & flag or t not in faces3 for t in faces(Q)))
                for x in POINTS:
                    pair = flag | 1 << x
                    minima.append(0 if x == q else 13 - sum(Q & pair == pair for Q in quads))
            ordered = [len(initially), *caps_degree, *caps, *initially, len(dom), *dom, *minima]
            (work / f'root-{case}-q{q}.in').write_text(' '.join(map(str, ordered))+'\n')
            print(case, q, ','.join(map(str, sorted(orbit))), flush=True)
            represented += len(orbit)
            if target == 125 and represented >= 2:
                break


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('catalogue', type=Path)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--target', type=int, choices=(124, 125, 127), default=127)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    plan(args.catalogue, args.directory, args.target)
