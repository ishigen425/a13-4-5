"""Verify and normalize labeled decompositions of degree-48 leaves."""

from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path

from a13_degree50_leaves import boundary, masks
from a13_high_link_reduce import action, automorphisms


def normalize(catalogue, decompositions, audit, output):
    triples = set(masks(3))
    quads = {q: tuple(boundary(q)) for q in masks(4)}
    leaves = {label: set(map(int, row)) for label, *row in
              map(str.split, catalogue.read_text().splitlines())}
    records = [line.split() for line in audit.read_text().splitlines()]
    if len(records) != len(leaves) or any(record[-1] != 'complete' for record in records):
        raise ValueError('incomplete decomposition search')
    expected = {label: int(number) for label, _, number, _, _ in records}
    if leaves.keys() != expected.keys():
        raise ValueError('decomposition logs do not cover the leaf catalogue')

    links = defaultdict(set)
    covered = {}
    current = None
    for line in decompositions.read_text().splitlines():
        if line in leaves:
            current = line
            covered[current] = sorted(triples - leaves[current])
            continue
        link = tuple(sorted(map(int, line.split())))
        if current is None or len(link) != 48 or link in links[current]:
            raise ValueError('bad or repeated link')
        if sorted(t for q in link for t in quads[q]) != covered[current]:
            raise ValueError(f'bad triple coverage for {current}')
        links[current].add(link)
    if any(len(links[label]) != count for label, count in expected.items()):
        raise ValueError('decomposition output and audit counts differ')
    if leaves.keys() != covered.keys():
        raise ValueError('decomposition output omits leaves')

    representatives = []
    for label, group in links.items():
        if not group:
            continue
        used = set(q for link in group for q in link)
        actions = [{q: action(q, permutation) for q in used}
                   for permutation in automorphisms(leaves[label])]
        while group:
            seed = min(group)
            orbit = {tuple(sorted(image[q] for q in seed)) for image in actions}
            if seed not in orbit or not orbit <= group:
                raise ValueError(f'incomplete decomposition orbit for {label}')
            group.difference_update(orbit)
            representatives.append(seed)

    with output.open('w') as file:
        for representative in sorted(representatives):
            print(*representative, file=file)
    print('leaves', len(leaves), 'links', sum(expected.values()), 'representatives', len(representatives))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('catalogue', type=Path)
    parser.add_argument('decompositions', type=Path)
    parser.add_argument('audit', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    normalize(args.catalogue, args.decompositions, args.audit, args.output)


if __name__ == '__main__':
    main()
