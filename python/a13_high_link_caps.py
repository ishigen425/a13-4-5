"""Project the unique-high, size-127 problem onto up to two old-point links."""
from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path

from a13_high_link_reduce import automorphisms, action
from steiner21_doubled_complement_quotient import IncrementalCadical
from steiner21_doubled_projected_cut_sat import Formula


def mask(row):
    return sum(1 << p for p in row)


def boundary(value):
    return tuple(value ^ (1 << p) for p in range(value.bit_length()) if value >> p & 1)


TRIPLES = frozenset(map(mask, combinations(range(12), 3)))
QUADS = {quad: frozenset(boundary(quad)) for quad in map(mask, combinations(range(12), 4))}
ORDINARY = {block: boundary(block) for block in map(mask, combinations(range(12), 5))}
ALL = {block: boundary(block) for block in map(mask, combinations(range(13), 5))}
PROOF_LIB = Path('/tmp/steiner_21_candidate_cadical.so')


@cache
def autom(leave):
    return automorphisms(set(leave))


def links(path):
    return [frozenset(map(int, line.split())) for line in path.read_text().splitlines()]


def structures(link):
    used = {face for q in link for face in boundary(q | (1 << 12))}
    leave = TRIPLES - {t for q in link for t in boundary(q)}
    group = [perm for perm in autom(leave) if {action(block, perm) for block in link} == link]
    assert group and len(leave) == 20
    old_degrees = [sum(block >> i & 1 for block in link) for i in range(12)]
    assert sorted(old_degrees) == [16] * 4 + [17] * 8
    tail = {block: faces for block, faces in ORDINARY.items() if used.isdisjoint(faces)}
    assert len(tail) == 392
    return used, group, old_degrees, tail


def point_orbits(sym, arity):
    unseen = set(combinations(range(12), arity))
    groups = []
    while unseen:
        first = min(unseen)
        orbit = {tuple(sorted(p[i] for i in first)) for p in sym}
        assert orbit <= unseen
        unseen -= orbit
        groups.append(tuple(sorted(orbit)))
    return groups


def promotions(link):
    owner = {triple: quad for quad in link for triple in QUADS[quad]}
    leave = TRIPLES - owner.keys()
    required = set()
    for quad, triples in QUADS.items():
        if quad in link:
            continue
        blockers = {owner[t] for t in triples if t in owner}
        if len(blockers) != 1:
            continue
        deleted, = blockers
        next_leave = (leave | QUADS[deleted]) - triples
        if any(faces <= next_leave for faces in QUADS.values()):
            required.add(quad)
    return required


def make_formula(link, used, old_degrees, tail, old, maximal=True, pair_bounds=True,
                 required_faces=(), saturated=False):
    f = Formula()
    bits = mask(old)
    variables = {block: f.variable() for block in tail if block & bits}
    star = defaultdict(list)
    for block, v in variables.items():
        for face in tail[block]:
            star[face].append(v)
    for choices in star.values():
        for a, b in combinations(choices, 2):
            f.add(-a, -b)
    for face in sorted(required_faces):
        if face & bits:
            f.add(*star[face])
    for point in old:
        f.exact_group_sum([(v,) for b, v in variables.items() if b >> point & 1],
                          49 - old_degrees[point])
        if maximal:
            for pentad, faces in ALL.items():
                if not pentad >> point & 1:
                    continue
                required = [q for q in faces if q >> point & 1]
                if used.isdisjoint(required):
                    f.add(*sorted({v for q in required for v in star[q]}))
    if pair_bounds:
        for a, b in combinations(range(12), 2):
            if not ((a in old) or (b in old)):
                continue
            pair = (1 << a) | (1 << b)
            root_blocks = sum(q & pair == pair for q in link)
            flags = () if saturated and (a, b) == old else tuple(f.variable() for _ in range(3))
            for first, second in zip(flags, flags[1:]):
                f.add(first, -second)
            f.exact_group_sum([*((v,) for q, v in variables.items() if q & pair == pair), flags],
                              17 - root_blocks)
    return f, variables


def decide(formula, conflicts, seed):
    engine = IncrementalCadical(PROOF_LIB)
    try:
        engine.api['set_option'](engine.solver, b'seed', seed)
        engine.add(formula.clauses)
        return engine.solve(formula.variables, conflicts)
    finally:
        engine.close()


def screen(args):
    selected = links(args.cat)
    if args.cnf is not None:
        if args.old is None or len(args.old) != args.arity or args.start >= len(selected):
            raise ValueError('CNF generation needs --start LINK and --old POINT [POINT]')
        link = selected[args.start]
        used, sym, degrees, tail = structures(link)
        old = tuple(sorted(args.old))
        assert len(set(old)) == len(old) and all(0 <= point < 12 for point in old)
        formula, _ = make_formula(link, used, degrees, tail, old, not args.plain, args.pairs,
                                  promotions(link) if args.promotions else (), args.saturated)
        formula.write(args.cnf)
        images = sorted({tuple(sorted(p[i] for i in old)) for p in sym})
        print(args.start, old, len(images), formula.variables, len(formula.clauses), images)
        return
    skip = ({int(line.split()[0]) for line in args.exclude.read_text().splitlines()}
            if args.exclude else set())
    tasks = []
    for i in range(args.start, args.stop or len(selected)):
        if i in skip:
            continue
        link = selected[i]
        structure = structures(link)
        for orbit in point_orbits(structure[1], args.arity):
            if args.exceptional and any(structure[2][p] != 16 for p in orbit[0]):
                continue
            if len(orbit) >= args.min_orbit:
                tasks.append((i, link, structure, orbit))
    tasks.sort(key=lambda task: (-len(task[3]), task[0], task[3][0]))
    for i, link, (used, _, old_degrees, tail), orbit in tasks[:args.take]:
        old = orbit[0]
        if args.dump_stars:
            assert len(old) == 1
            p, = old
            candidates = [b for b in tail if b >> p & 1]
            print(i, p, mask(a for a, in orbit), len(candidates), 49 - old_degrees[p], *candidates)
            continue
        if args.dump_pairs:
            assert len(old) == 2
            pair = mask(old)
            candidates = [b for b in tail if b & pair == pair]
            rooted = sum(b & pair == pair for b in link)
            print(i, 12 * old[0] + old[1], rooted, len(candidates), 17 - rooted, *candidates)
            continue
        formula, variables = make_formula(link, used, old_degrees, tail, old,
                                          not args.plain, args.pairs,
                                          promotions(link) if args.promotions else (), args.saturated)
        status, model = decide(formula, args.budget, args.seed)
        if status == 10:
            found = [b for b, v in variables.items() if v in model]
            assert all(all(q not in used for q in boundary(b)) for b in found)
            assert all((a & b).bit_count() <= 3 for a, b in combinations(found, 2))
            assert all(sum(b >> p & 1 for b in found) == 49 - old_degrees[p] for p in old)
        print(i, ','.join(map(str, old)), len(orbit), status, formula.variables, len(formula.clauses),
              'orbit=' + ':'.join(','.join(map(str, row)) for row in orbit), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('cat', type=Path)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    parser.add_argument('--arity', type=int, choices=(1, 2), default=1)
    parser.add_argument('--min-orbit', type=int, default=1)
    parser.add_argument('--budget', type=int, default=50000)
    parser.add_argument('--seed', type=int, default=7109)
    parser.add_argument('--plain', action='store_true')
    parser.add_argument('--pairs', action='store_true')
    parser.add_argument('--dump-stars', action='store_true')
    parser.add_argument('--dump-pairs', action='store_true')
    parser.add_argument('--exceptional', action='store_true')
    parser.add_argument('--saturated', action='store_true')
    parser.add_argument('--promotions', action='store_true')
    parser.add_argument('--exclude', type=Path)
    parser.add_argument('--take', type=int)
    parser.add_argument('--old', type=int, nargs='+')
    parser.add_argument('--cnf', type=Path)
    screen(parser.parse_args())
