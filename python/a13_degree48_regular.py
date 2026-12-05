"""Validate and normalize maximal degree-48 links with a 7-regular leave."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

from a13_degree49_links import QUADS, TRIPLES, can_augment
from a13_degree50_leaves import boundary, canonical, mask, points
from a13_high_link_reduce import action


def link_signature(edges):
    graph = defaultdict(set)
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    rest = set(graph)
    components = 0
    while rest:
        queue = [rest.pop()]
        components += 1
        for p in queue:
            new = graph[p] & rest
            queue.extend(new)
            rest.difference_update(new)
    return components, sum(len(adjacent) == 4 for adjacent in graph.values())


def normalize_leaves(directory):
    normalized = set()
    for shape in range(1, 5):
        stem = directory / f"regular-{shape}"
        if not stem.with_suffix(".log").read_text().startswith(f"shape {shape} exact "):
            raise ValueError(f"the leave search for shape {shape} did not exhaust")
        group = set()
        for line in stem.with_suffix(".rooted").read_text().splitlines():
            leave = set(map(int, line.split()))
            assert len(leave) == 28 and leave <= TRIPLES
            assert sorted(Counter(v for t in leave for v in points(t)).values()) == [7] * 12
            assert set(Counter(p for t in leave for p in boundary(t)).values()) <= {2, 4}
            assert not can_augment(leave)
            group.add(canonical(leave, link_signature))
        print(shape, len(group))
        normalized.update(group)
    with (directory / "regular.canonical").open("w") as out:
        for i, leave in enumerate(sorted(normalized)):
            print(f"regular-{i}", *leave, file=out)
    print("all", len(normalized))


def automorphisms(leave):
    vertices = range(12)
    pair_degree = [[0] * 12 for _ in vertices]
    for triple in leave:
        for a, b in combinations(points(triple), 2):
            pair_degree[a][b] += 1
            pair_degree[b][a] += 1
    signatures = [tuple(sorted(row)) for row in pair_degree]
    options = {p: [q for q in vertices if signatures[p] == signatures[q]] for p in vertices}
    image = {}
    unused = set(vertices)

    def candidates(p):
        checks = [(mask((p, a, b)) in leave, mask((x, y)))
                  for (a, x), (b, y) in combinations(image.items(), 2)]
        return [q for q in options[p] if q in unused
                and all(pair_degree[p][a] == pair_degree[q][x] for a, x in image.items())
                and all((((1 << q) | pair) in leave) == present for present, pair in checks)]

    def visit():
        if len(image) == 12:
            yield tuple(image[p] for p in vertices)
            return
        p, choices = min(((p, candidates(p)) for p in vertices if p not in image),
                         key=lambda item: len(item[1]))
        for q in choices:
            image[p] = q
            unused.remove(q)
            yield from visit()
            unused.add(q)
            del image[p]

    return list(visit())


def normalize_links(directory):
    leaves = {label: set(map(int, row)) for label, *row in
              map(str.split, (directory / "regular.canonical").read_text().splitlines())}
    records = [line.split() for line in (directory / "regular.labeled.log").read_text().splitlines()]
    if {row[0] for row in records} != leaves.keys() or any(row[-1] != "complete" for row in records):
        raise ValueError("the regular link decomposition did not exhaust")
    sizes = {label: int(number) for label, _, number, _, _ in records}
    expected = {label: sorted(TRIPLES - leave) for label, leave in leaves.items()}

    groups = {}
    for line in (directory / "regular.labeled").read_text().splitlines():
        if line in leaves:
            assert line not in groups
            groups[line] = set()
            label = line
        else:
            link = tuple(sorted(map(int, line.split())))
            assert len(link) == 48 and link not in groups[label]
            assert sorted(t for w in link for t in QUADS[w]) == expected[label]
            groups[label].add(link)
    assert {label: len(group) for label, group in groups.items()} == sizes

    result = []
    for label, links in groups.items():
        if not links:
            continue
        quads = set(w for link in links for w in link)
        actions = [{w: action(w, permutation) for w in quads}
                   for permutation in automorphisms(leaves[label])]
        while links:
            seed = min(links)
            orbit = {tuple(sorted(image[w] for w in seed)) for image in actions}
            assert seed in orbit and orbit <= links
            links.difference_update(orbit)
            result.append(seed)
    with (directory / "regular.reps").open("w") as out:
        for link in sorted(result):
            print(*link, file=out)
    print("links", sum(sizes.values()), "representatives", len(result))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("leaves", "links"))
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    if args.stage == "leaves":
        normalize_leaves(args.directory)
    else:
        normalize_links(args.directory)


if __name__ == "__main__":
    main()
