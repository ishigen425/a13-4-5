"""Join two degree-51 links along their common seventeen triples."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

from a13_octahedron_extension import representatives
from a13_one_root_extension import boundary
from a13_orbit_packing import mask, members
from steiner21_doubled_projected_cut_sat import Formula
from steiner21_translation16 import exact_count


OLD = range(11)


def pair_completions(system):
    third = [[-1] * 11 for _ in OLD]
    degrees = [0] * 11
    for a, b, c in system:
        for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
            assert third[x][y] == -1
            third[x][y] = third[y][x] = z
        for x in (a, b, c):
            degrees[x] += 1
    return third, degrees


def isomorphisms(source, target):
    """Propagate each mapped pair to its third point when one exists."""
    s, sd = pair_completions(source)
    t, td = pair_completions(target)

    def grow(mapped, used):
        if len(mapped) == 11:
            yield tuple(mapped[x] for x in OLD)
            return
        choices = {}
        for x in OLD:
            if x not in mapped:
                choices[x] = [y for y in OLD if y not in used and sd[x] == td[y]
                              and all((s[x][a] >= 0) == (t[y][b] >= 0)
                                      for a, b in mapped.items())]
        x = min(choices, key=lambda a: len(choices[a]))
        for y in choices[x]:
            extension = mapped | {x: y}
            images = used | {y}
            while True:
                added = {}
                consistent = True
                for a, b in combinations(extension, 2):
                    c, d = s[a][b], t[extension[a]][extension[b]]
                    if c == -1 or d == -1:
                        consistent = c == d
                    elif c in extension:
                        consistent = extension[c] == d
                    elif c in added:
                        consistent = added[c] == d
                    elif d in images or d in added.values() or sd[c] != td[d]:
                        consistent = False
                    else:
                        added[c] = d
                    if not consistent:
                        break
                if not consistent:
                    break
                if not added:
                    yield from grow(extension, images)
                    break
                extension.update(added)
                images.update(added.values())

    if sorted(sd) == sorted(td):
        yield from grow({}, set())


def relabel_arm(arm, permutation):
    return tuple(sorted(mask(permutation[x] for x in members(quad)) for quad in arm))


def root_arms(quads):
    for point in range(12):
        triples = []
        arm = []
        for quad in quads:
            reduced = tuple(x - (x > point) for x in quad if x != point)
            if point in quad:
                triples.append(reduced)
            else:
                arm.append(mask(reduced))
        assert len(triples) == 17 and len(arm) == 34
        yield tuple(sorted(triples)), tuple(sorted(arm))


def cores():
    classes = []
    for internal in range(4):
        for quads in representatives(internal):
            for triples, arm in root_arms(quads):
                for reference, group, arms in classes:
                    permutation = next(isomorphisms(triples, reference), None)
                    if permutation is not None:
                        image = relabel_arm(arm, permutation)
                        arms.add(min(relabel_arm(image, automorphism) for automorphism in group))
                        break
                else:
                    group = tuple(isomorphisms(triples, triples))
                    classes.append((triples, group, {min(relabel_arm(arm, p) for p in group)}))

    assert len(classes) == 2 and sum(len(arms) for _, _, arms in classes) == 35
    paired = 0
    disjoint = 0
    catalogue = []
    for common, group, arms in classes:
        ordered = sorted(arms)
        orbits = [sorted({relabel_arm(arm, p) for p in group}) for arm in ordered]
        known = set()
        for i, left in enumerate(ordered):
            for orbit in orbits[i:]:
                for right in orbit:
                    paired += 1
                    if not set(left).isdisjoint(right):
                        continue
                    disjoint += 1
                    blocked = tuple(sorted((*left, *right)))
                    if blocked in known:
                        continue
                    known.add(blocked)
                    core = tuple(sorted([mask(t) | (3 << 11) for t in common] +
                                        [a | (1 << 11) for a in left] +
                                        [b | (1 << 12) for b in right]))
                    assert len(core) == 85
                    assert len({face for block in core for face in boundary(block)}) == 425
                    assert [sum(block >> q & 1 for block in core) for q in (11, 12)] == [51, 51]
                    catalogue.append(core)
    assert (paired, disjoint, len(catalogue)) == (1828, 2, 2)
    return tuple(catalogue)


def formula(core, target):
    used = {face for block in core for face in boundary(block)}
    model = Formula()
    rows = defaultdict(list)
    candidates = []
    for points in combinations(OLD, 5):
        block = mask(points)
        faces = boundary(block)
        if used.isdisjoint(faces):
            variable = model.variable()
            candidates.append(block)
            for face in faces:
                rows[face].append(variable)
    for row in rows.values():
        for a, b in combinations(row, 2):
            model.add(-a, -b)
    model.variables = exact_count(model.clauses, model.variables,
                                  list(range(2, len(candidates) + 2)), target - len(core))
    return model


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--case", type=int, choices=range(2), default=0)
    parser.add_argument("--target", type=int, default=120)
    parser.add_argument("--catalogue", action="store_true")
    args = parser.parse_args()
    catalogue = cores()
    if args.catalogue:
        args.output.write_text("".join(" ".join(map(str, row)) + "\n" for row in catalogue))
    else:
        formula(catalogue[args.case], args.target).write(args.output)


if __name__ == "__main__":
    main()
