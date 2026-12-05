"""Assemble verified degree-48 link representatives with at least two 17-pairs."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from a13_degree49_links import partitions
from a13_degree50_join import QUADS, TRIPLES, faces


PROFILES = tuple(sorted((p for p in partitions(12, 4) if len(p) <= 10),
                        key=lambda p: (len(p), p)))


def assemble(directory, output):
    representatives = []
    quad_faces = {quad: faces(quad) for quad in QUADS}
    for profile in PROFILES:
        stem = directory / profile
        log = stem.with_suffix('.log').read_text()
        if not log.startswith('exhausted '):
            raise ValueError(f'leaf search did not exhaust for {profile}')
        _, leaves, _, decompositions, _, count = stem.with_suffix('.links.log').read_text().split()
        links = [tuple(map(int, line.split())) for line in
                 stem.with_suffix('.reps').read_text().splitlines()]
        if len(set(links)) != int(count) or len(links) != int(count):
            raise ValueError(f'link count mismatch for {profile}')
        expected = sorted([4] * (12 - len(profile)) + [4 + 3 * int(d) for d in profile])
        for link in links:
            if len(link) != 48 or not set(link) <= QUADS:
                raise ValueError(f'invalid quadruple family for {profile}')
            covered = set().union(*(quad_faces[w] for w in link))
            if len(covered) != 192:
                raise ValueError(f'repeated triple in link for {profile}')
            leave = TRIPLES - covered
            incidence = Counter(v for v in range(12) for w in leave if w >> v & 1)
            if sorted(incidence.values()) != expected or any(boundary <= leave for boundary in quad_faces.values()):
                raise ValueError(f'nonmaximal link or incorrect deficits for {profile}')
        print(profile, leaves, decompositions, count)
        representatives.extend(links)
    with output.open('w') as file:
        for link in sorted(representatives):
            print(*link, file=file)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, nargs='?')
    parser.add_argument('output', type=Path, nargs='?')
    args = parser.parse_args()
    if args.directory is None:
        print(*PROFILES, sep='\n')
    elif args.output is None:
        parser.error('the catalogue output path is required')
    else:
        assemble(args.directory, args.output)


if __name__ == '__main__':
    main()
