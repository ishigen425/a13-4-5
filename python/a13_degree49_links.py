"""Validate and normalize the degree-49 leave and link catalogues."""

import argparse
from collections import Counter
from pathlib import Path

from a13_degree50_leaves import boundary, canonical, masks, points
from a13_high_link_reduce import action, automorphisms


TRIPLES = set(masks(3))
QUADS = {quad: tuple(boundary(quad)) for quad in masks(4)}


def can_augment(leave):
    return any(leave.issuperset(faces) for faces in QUADS.values())


def normalize_leaves(directory, profile):
    source = directory / f"degree49-{profile}.txt"
    if not source.with_suffix(".log").read_text().startswith("exhausted"):
        raise ValueError(f"the leave search for {profile} did not exhaust")
    degrees = sorted([4] * (12 - len(profile)) + [4 + 3 * int(beta) for beta in profile])
    leaves = set()
    for line in source.read_text().splitlines():
        leave = set(map(int, line.split()))
        assert len(leave) == 24 and leave <= TRIPLES
        assert not any(degree % 2 for degree in Counter(e for t in leave for e in boundary(t)).values())
        assert sorted(Counter(p for t in leave for p in points(t)).values()) == degrees
        leaves.add(canonical(leave))
    with (directory / f"{profile}.canonical").open("w") as out:
        for index, leave in enumerate(sorted(leaves)):
            print(f"{profile}-{index}", *leave, file=out)
    print(profile, len(leaves), sum(not can_augment(set(row)) for row in leaves))


def partitions(total, limit):
    if total == 0:
        yield ""
    for part in range(min(total, limit), 0, -1):
        for suffix in partitions(total - part, part):
            yield str(part) + suffix


def normalize_links(directory, profile):
    source = directory / f"{profile}.labeled"
    leaves = {label: set(map(int, row)) for label, *row in
              map(str.split, (directory / f"{profile}.canonical").read_text().splitlines())}
    audit = directory / f"{profile}.labeled.log"
    records = [line.split() for line in audit.read_text().splitlines()]
    if {row[0] for row in records} != set(leaves) or any(row[-1] != "complete" for row in records):
        raise ValueError(f"the link decomposition for {profile} did not exhaust")
    sizes = {label: int(number) for label, _, number, _, _ in records}
    expected = {label: sorted(TRIPLES - leave) for label, leave in leaves.items()}

    groups = {}
    for line in source.read_text().splitlines():
        if line in leaves:
            assert line not in groups
            groups[line] = set()
            label = line
            continue
        link = tuple(map(int, line.split()))
        assert len(link) == 49 and link not in groups[label]
        assert sorted(face for quad in link for face in QUADS[quad]) == expected[label]
        groups[label].add(link)
    assert {label: len(group) for label, group in groups.items()} == sizes
    representatives = maximal_count = 0
    with (directory / f"{profile}.reps").open("w") as full, \
         (directory / f"{profile}.maximal.reps").open("w") as maximal:
        for label, group in groups.items():
            if not group:
                continue
            leave = leaves[label]
            maximal_leave = not can_augment(leave)
            actions = [{quad: action(quad, permutation) for quad in QUADS}
                       for permutation in automorphisms(leave)]
            while group:
                seed = min(group)
                orbit = {tuple(sorted(image[quad] for quad in seed)) for image in actions}
                assert seed in orbit and orbit <= group
                group.difference_update(orbit)
                print(label, *seed, file=full)
                representatives += 1
                if maximal_leave:
                    print(*seed, file=maximal)
                    maximal_count += 1
    print(profile, sum(sizes.values()), representatives, maximal_count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("leaves", "links"))
    parser.add_argument("directory", type=Path)
    parser.add_argument("profile", choices=tuple(partitions(8, 8)))
    args = parser.parse_args()
    if args.stage == "leaves":
        normalize_leaves(args.directory, args.profile)
    else:
        normalize_links(args.directory, args.profile)


if __name__ == "__main__":
    main()
