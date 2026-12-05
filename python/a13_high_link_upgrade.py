"""Identify degree-50 links whose augmentation has a classified degree-51 link."""
from argparse import ArgumentParser
from itertools import combinations, permutations, product
from pathlib import Path


def support(mask):
    return tuple(i for i in range(12) if mask >> i & 1)


def boundary(mask):
    return tuple(mask ^ (1 << i) for i in support(mask))


def masks(size):
    return tuple(sum(1 << i for i in row) for row in combinations(range(12), size))


TRIPLES = set(masks(3))
QUADS = masks(4)
IDX = {q: i for i, q in enumerate(QUADS)}
SUPPORTS = tuple(map(support, QUADS))


def leave(link):
    return TRIPLES - {f for q in link for f in boundary(q)}


def normalizing_map(uncovered):
    assert len(uncovered) == 16
    edges = {pair for face in uncovered for pair in boundary(face)}
    unused = set(range(12))
    normalized = []
    while unused:
        first = min(unused)
        component = {first}
        while True:
            add = {q for p in component for q in unused - component
                   if ((1 << p) | (1 << q)) in edges}
            if not add:
                break
            component |= add
        unused -= component
        assert len(component) == 6
        opposites = [(a, b) for a, b in combinations(sorted(component), 2)
                     if ((1 << a) | (1 << b)) not in edges]
        assert len(opposites) == 3 and len({i for pair in opposites for i in pair}) == 6
        normalized.extend(i for pair in opposites for i in pair)
    return tuple(normalized.index(i) for i in range(12))


def actions():
    pairs = tuple(permutations(range(3)))
    flips = tuple(product((0, 1), repeat=3))
    within = [tuple(2 * p[i] + (j ^ f[i]) for i in range(3) for j in (0, 1))
              for p in pairs for f in flips]
    for swap in (0, 1):
        for first, second in product(within, repeat=2):
            yield tuple(x + 6 * swap for x in first) + tuple(x + 6 * (1 - swap) for x in second)


def image(row, p):
    a, b, c, d = row
    return (1 << p[a]) | (1 << p[b]) | (1 << p[c]) | (1 << p[d])


def canonical(link, images):
    perm = normalizing_map(leave(link))
    terms = [IDX[image(support(q), perm)] for q in link]
    return min(tuple(sorted(row[q] for q in terms)) for row in images)


def read(path):
    return tuple(tuple(map(int, line.split())) for line in path.read_text().splitlines())


def main(args):
    images = [tuple(image(row, p) for row in SUPPORTS) for p in actions()]
    assert len(images) == len(set(images)) == 4608
    target = {canonical(link, images): i for i, link in enumerate(read(args.full))}
    assert len(target) == 17
    for i, link in enumerate(read(args.near)):
        uncovered = leave(link)
        assert len(uncovered) == 20
        for q in QUADS:
            if set(boundary(q)) <= uncovered:
                full = canonical((*link, q), images)
                assert full in target
                print(i, q, target[full], flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('near', type=Path)
    parser.add_argument('full', type=Path)
    main(parser.parse_args())
