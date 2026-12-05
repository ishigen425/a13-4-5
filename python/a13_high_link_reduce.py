"""Reduce a complete fixed-leave enumeration under leave automorphisms."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations
from pathlib import Path


BASE = tuple(range(12))


def support(mask):
    return tuple(point for point in BASE if mask >> point & 1)


def action(mask, permutation):
    return sum(1 << permutation[point] for point in support(mask))


def automorphisms(leave):
    triples = tuple(map(support, leave))
    pair_counts = defaultdict(int)
    for triple in triples:
        for x, y in combinations(triple, 2):
            pair_counts[x, y] += 1
            pair_counts[y, x] += 1
    signatures = [tuple(sorted(pair_counts[i, j] for j in BASE if i != j)) for i in BASE]
    classes = [tuple(j for j in BASE if signatures[i] == signatures[j]) for i in BASE]
    order = sorted(BASE, key=lambda i: (len(classes[i]), -sum(signatures[i]), i))
    image = [-1] * len(BASE)
    result = []

    def search(depth, used):
        if depth == len(BASE):
            result.append(tuple(image))
            return
        point = order[depth]
        assigned = order[:depth]
        pair_tests = [(i, pair_counts[point, i]) for i in assigned]
        triple_tests = [((1 << image[i]) | (1 << image[j]),
                         ((1 << point) | (1 << i) | (1 << j)) in leave)
                        for i, j in combinations(assigned, 2)]
        for target in classes[point]:
            bit = 1 << target
            if used & bit or any(pair_counts[target, image[i]] != count for i, count in pair_tests):
                continue
            if any(((bit | pair) in leave) != present for pair, present in triple_tests):
                continue
            image[point] = target
            search(depth + 1, used | bit)

    search(0, 0)
    return result


def catalogue(label, path):
    for row in path.read_text().splitlines():
        found, *masks = row.split()
        if found == label:
            return set(map(int, masks))
    raise ValueError(f'unknown leave {label}')


def main(label, raw, output, catalog):
    leave = catalogue(label, catalog)
    autom = automorphisms(leave)
    rows = [tuple(sorted(map(int, row.split()))) for row in raw.read_text().splitlines()]
    assert len(set(rows)) == len(rows)
    covered = {sum(1 << point for point in triple)
               for triple in combinations(BASE, 3)} - leave
    all_quads = {sum(1 << point for point in quad) for quad in combinations(BASE, 4)}
    maps = [{quad: action(quad, permutation) for quad in all_quads} for permutation in autom]
    for row in rows:
        faces = sorted(quad - (1 << point) for quad in row for point in support(quad))
        assert len(row) == 50 and set(row) <= all_quads and faces == sorted(covered)
    left = set(rows)
    representatives = []
    while left:
        first = min(left)
        orbit = {tuple(sorted(image[quad] for quad in first)) for image in maps}
        assert first == min(orbit) and orbit <= left
        left -= orbit
        representatives.append(first)
    output.write_text(''.join(' '.join(map(str, row)) + '\n' for row in representatives))
    print(label, len(autom), len(rows), len(representatives), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('label')
    parser.add_argument('raw', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--catalogue', type=Path,
                        default=Path(__file__).parent / 'a13_witnesses' / 'degree50-leaves.txt')
    args = parser.parse_args()
    main(args.label, args.raw, args.output, args.catalogue)
