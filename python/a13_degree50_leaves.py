"""Validate and canonically relabel the enumerated degree-50 leaves."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path


N = 12


def points(mask):
    return [i for i in range(N) if mask >> i & 1]


def mask(vertices):
    return sum(1 << i for i in vertices)


def masks(size, n=N):
    return [mask(q) for q in combinations(range(n), size)]


def boundary(block):
    return [block ^ (1 << i) for i in points(block)]


def validate(leave, profile):
    assert len(leave) == len(set(leave)) == 20
    assert all(t.bit_count() == 3 and t < 1 << N for t in leave)
    degrees = Counter(i for t in leave for i in points(t))
    assert sorted(degrees.values()) == sorted([4] * (N - len(profile)) + [4 + 3 * int(x) for x in profile])
    assert not any(k % 2 for k in Counter(e for t in leave for e in boundary(t)).values())


def canonical(leave, link_signature=len):
    edges = [tuple(points(t)) for t in leave]
    incident = [[] for _ in range(N)]
    for edge in edges:
        for v in edge:
            incident[v].append(tuple(u for u in edge if u != v))

    def name(keys):
        rank = {key: i for i, key in enumerate(sorted(set(keys)))}
        return tuple(rank[key] for key in keys)

    def search(colors):
        while True:
            colors_refined = name([(colors[v], tuple(sorted(tuple(sorted((colors[u], colors[w])))
                                                          for u, w in incident[v]))) for v in range(N)])
            if colors_refined == colors:
                break
            colors = colors_refined
        classes = defaultdict(list)
        for v, color in enumerate(colors):
            classes[color].append(v)
        if len(classes) == N:
            return tuple(sorted(mask(colors[u] for u in edge) for edge in edges))
        _, _, cell = min((len(cell), color, cell) for color, cell in classes.items() if len(cell) > 1)
        return min(search(name([(c, u == v) for u, c in enumerate(colors)])) for v in cell)

    return search(name([link_signature(row) for row in incident]))


def component_profile(leave):
    todo = set(leave)
    found = []
    while todo:
        start = min(todo)
        todo.remove(start)
        component = [start]
        vertices = 0
        for t in component:
            vertices |= t
            linked = {u for u in todo if (t & u).bit_count() == 2}
            todo -= linked
            component.extend(linked)
        found.append((len(component), vertices.bit_count()))
    return tuple(sorted(found))


def catalogue(directory):
    records = {}
    for profile in ('4', '31', '22', '211', '1111'):
        log = (directory / f'degree50-{profile}.log').read_text()
        if not log.startswith('exhausted'):
            raise RuntimeError(log)
        same = set()
        for line in (directory / f'degree50-{profile}.txt').read_text().splitlines():
            leave = tuple(map(int, line.split()))
            validate(leave, profile)
            same.add(canonical(leave))
        records[profile] = same
        print(profile, len(same), sorted(Counter(component_profile(leave) for leave in same).items()), flush=True)
    return records


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    out = []
    for profile, leaves in catalogue(args.directory).items():
        for i, leave in enumerate(sorted(leaves)):
            out.append(f'{profile}-{i} ' + ' '.join(map(str, leave)))
    args.output.write_text(''.join(line + '\n' for line in out))


if __name__ == '__main__':
    main()
