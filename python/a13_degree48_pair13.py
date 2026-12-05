"""Enumerate maximal 48-block links having a point of degree 13."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

from a13_high_link_reduce import action, automorphisms


def mask(vertices):
    return sum(1 << p for p in vertices)


def points(word, size):
    return [p for p in range(size) if word >> p & 1]


def boundary(word, size):
    return [word ^ (1 << p) for p in points(word, size)]


def triangle_links(output):
    # The leave of a thirteen-triangle packing on ten points is K(1,3) and three edges.
    matching = ((4, 5), (6, 7), (8, 9))
    leave = {*matching, (0, 1), (0, 2), (0, 3)}
    edges = {e: i for i, e in enumerate(sorted(set(combinations(range(10), 2)) - leave))}
    through = defaultdict(list)
    triangles = []
    for tri in combinations(range(10), 3):
        pairs = list(combinations(tri, 2))
        if any(e in leave for e in pairs):
            continue
        incidence = mask(edges[e] for e in pairs)
        word = mask(tri)
        triangles.append(word)
        for e in pairs:
            through[edges[e]].append((incidence, word))

    group = [(0, *leaves, *(edge[i ^ flip] for edge, flip in zip(order, flips) for i in (0, 1)))
             for leaves in permutations(range(1, 4)) for order in permutations(matching)
             for flips in product((0, 1), repeat=3)]
    maps = {t: [mask(p[i] for i in points(t, 10)) for p in group] for t in triangles}
    selected = []
    complete = set()

    def search(remaining):
        if not remaining:
            complete.add(tuple(sorted(selected)))
            return
        best = None
        for i, candidates in through.items():
            if not remaining >> i & 1:
                continue
            available = [(m, word) for m, word in candidates if m & remaining == m]
            if not available:
                return
            if best is None or len(available) < len(best):
                best = available
        for incidence, word in best:
            selected.append(word)
            search(remaining ^ incidence)
            selected.pop()

    search((1 << len(edges)) - 1)
    count = len(complete)
    representatives = []
    while complete:
        seed = min(complete)
        orbit = {tuple(sorted(maps[t][i] for t in seed)) for i in range(len(group))}
        assert orbit <= complete
        complete -= orbit
        representatives.append(seed)
    assert count == 144 and len(representatives) == 2
    output.write_text(''.join(' '.join(map(str, row)) + '\n' for row in representatives))
    print(count, 'labeled triangle links;', len(representatives), 'representatives')


def canonical_form(blocks, size):
    supports = [points(q, size) for q in blocks]
    incident = [[tuple(x for x in block if x != i) for block in supports if i in block]
                for i in range(size)]

    def name(keys):
        ids = {k: i for i, k in enumerate(sorted(set(keys)))}
        return tuple(ids[k] for k in keys)

    def search(colors):
        while True:
            refined = name([(colors[i], tuple(sorted(tuple(sorted(colors[v] for v in block))
                                                      for block in incident[i]))) for i in range(size)])
            if colors == refined:
                break
            colors = refined
        classes = defaultdict(list)
        for i, color in enumerate(colors):
            classes[color].append(i)
        if len(classes) == size:
            return tuple(sorted(mask(colors[x] for x in block) for block in supports)), colors
        _, _, cell = min((len(vertices), color, vertices) for color, vertices in classes.items()
                         if len(vertices) > 1)
        return min(search(name([(color, i == v) for i, color in enumerate(colors)])) for v in cell)

    return search(name(list(map(len, incident))))


def extend_cores(core_path, output):
    triples = set(map(mask, combinations(range(11), 3)))
    cores = set()
    root = ()
    for raw in core_path.read_text().splitlines():
        if raw.startswith('root '):
            root = tuple((1 << 10) | t for t in map(int, raw.split()[1:]))
            continue
        code = (*root, *map(int, raw.split()))
        covered = {t for q in code for t in boundary(q, 11)}
        assert len(code) == 35 and len(covered) == 140 and covered <= triples
        cores.add(canonical_form(code, 11)[0])
    assert len(cores) == 11
    maximal = set()
    labeled_count = 0
    for code in sorted(cores):
        leave = sorted(triples - {t for q in code for t in boundary(q, 11)})
        compatible = [mask(i for i, u in enumerate(leave) if (t & u).bit_count() <= 1)
                      for t in leave]
        chosen = []

        def search(pool, all_compatible, left):
            nonlocal labeled_count
            if left == 0:
                if not all_compatible:
                    labeled_count += 1
                    maximal.add(canonical_form(code + tuple(chosen), 12)[0])
                return
            while pool.bit_count() >= left:
                bit = pool & -pool
                j = bit.bit_length() - 1
                pool ^= bit
                chosen.append(leave[j] | (1 << 11))
                search(pool & compatible[j], all_compatible & compatible[j], left - 1)
                chosen.pop()

        available = (1 << len(leave)) - 1
        search(available, available, 13)
    assert labeled_count == 711 and len(maximal) == 312
    output.write_text(''.join(' '.join(map(str, row)) + '\n' for row in sorted(maximal)))
    print(len(cores), 'optimal cores;', labeled_count, 'labeled maximal extensions;', len(maximal), 'representatives')


def overlap_histogram(links):
    groups = defaultdict(set)
    for row in links.read_text().splitlines():
        link = tuple(map(int, row.split()))
        assert len(link) == 48
        for p in range(12):
            lower = (1 << p) - 1
            common, arm = [], []
            for q in link:
                compressed = (q & lower) | ((q >> 1) & ~lower)
                (common if q >> p & 1 else arm).append(compressed)
            if len(common) == 13:
                representative, relabeling = canonical_form(common, 11)
                groups[representative].add(tuple(sorted(action(q, relabeling) for q in arm)))

    counts = Counter()
    for common, arms in groups.items():
        # automorphisms() uses twelve labels. Fix the unused final label.
        autos = [p for p in automorphisms(set(common)) if p[11] == 11]
        orbits = {}
        for arm in sorted(arms):
            images = {tuple(sorted(action(q, p) for q in arm)) for p in autos}
            orbits.setdefault(min(images), images)
        for a, b in combinations_with_replacement(sorted(orbits), 2):
            counts.update(len(set(a).intersection(image)) for image in orbits[b])
    assert len(groups) == 126 and min(counts) == 3
    print(len(groups), 'triple classes; ordinary-arm overlaps:', sorted(counts.items()))


def main():
    parser = ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest='stage', required=True)
    triangles = subparsers.add_parser('triangles')
    triangles.add_argument('output', type=Path)
    join = subparsers.add_parser('extend')
    join.add_argument('cores', type=Path)
    join.add_argument('output', type=Path)
    overlaps = subparsers.add_parser('overlaps')
    overlaps.add_argument('links', type=Path)
    args = parser.parse_args()
    if args.stage == 'triangles':
        triangle_links(args.output)
    elif args.stage == 'extend':
        extend_cores(args.cores, args.output)
    else:
        overlap_histogram(args.links)


if __name__ == '__main__':
    main()
