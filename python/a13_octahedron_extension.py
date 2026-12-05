"""Classify degree-51 links and encode their off-root extensions."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path

from a13_orbit_packing import mask
from steiner21_doubled_projected_cut_sat import Formula
from steiner21_translation16 import count_thresholds, exact_count


OLD = range(12)
APEX = 1 << 12
SIX = tuple(range(6))
EDGES = tuple(combinations(SIX, 2))
EDGE_INDEX = {edge: i for i, edge in enumerate(EDGES)}
INTERNAL = tuple(tuple(p for pair in used for p in (2 * pair, 2 * pair + 1))
                 for used in combinations(range(3), 2))


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *tail = vertices
    for mate in tail:
        for remainder in matchings(tuple(vertex for vertex in tail if vertex != mate)):
            yield ((first, mate), *remainder)


def factorizations():
    """List the five disjoint matchings partitioning the edges of K6."""
    factors = tuple(sorted(matchings(SIX)))
    layouts = tuple(row for row in combinations(factors, 5)
                    if len({edge for matching in row for edge in matching}) == 15)
    assert len(factors) == 15 and len(layouts) == 6
    assert all(len(set(a) & set(b)) == 1 for a, b in combinations(layouts, 2))
    return layouts


def octahedron_group():
    return tuple(tuple(2 * order[p // 2] + ((p % 2) ^ flips[p // 2]) for p in SIX)
                 for order, flips in product(permutations(range(3)), product(range(2), repeat=3)))


def image(layout, permutation):
    return tuple(sorted(tuple(sorted(tuple(sorted((permutation[a], permutation[b])))
                                     for a, b in matching))
                        for matching in layout))


def factorization_representatives(layouts, group):
    pending = set(layouts)
    while pending:
        seed = min(pending)
        pending.difference_update(image(seed, permutation) for permutation in group)
        yield seed


def induced_factor_group(layouts, group):
    index = {layout: i for i, layout in enumerate(layouts)}
    return tuple(sorted({tuple(index[image(layout, permutation)] for layout in layouts)
                         for permutation in group}))


def within_factor_group(layout, group):
    index = {matching: i for i, matching in enumerate(layout)}
    return tuple(sorted({tuple(index[image((matching,), permutation)[0]] for matching in layout)
                         for permutation in group if image(layout, permutation) == layout}))


def bijection_representatives(size, left_group, right_group):
    pending = set(permutations(range(size)))
    while pending:
        seed = min(pending)
        pending.difference_update(tuple(right[seed[left[i]]] for i in range(size))
                                  for left, right in product(left_group, right_group))
        yield seed


def verify_link(quads):
    """Check the prescribed two octahedron boundaries are the entire triple leave."""
    leave = {mask(triple) for start in (0, 6)
             for triple in product(*[(start + offset, start + offset + 1) for offset in (0, 2, 4)])}
    used = [mask(triple) for quad in quads for triple in combinations(quad, 3)]
    expected = {mask(triple) for triple in combinations(OLD, 3)} - leave
    if len(quads) != 51 or len(used) != len(set(used)) or set(used) != expected:
        raise ValueError("the rooted quadruples do not cover the octahedral triple complement")


def links():
    layouts = factorizations()
    group = octahedron_group()
    reps = tuple(factorization_representatives(layouts, group))
    internal = [tuple(start + p for pair in selected for p in (2 * pair, 2 * pair + 1))
                for start in (0, 6) for selected in combinations(range(3), 2)]
    for left, right in product(reps, repeat=2):
        left_group = within_factor_group(left, group)
        right_group = within_factor_group(right, group)
        for alignment in bijection_representatives(5, left_group, right_group):
            cross = [(*a, b[0] + 6, b[1] + 6) for i in range(5)
                     for a, b in product(left[i], right[alignment[i]])]
            quads = tuple(sorted([*internal, *cross]))
            verify_link(quads)
            yield "common", quads

    factor_group = induced_factor_group(layouts, group)
    for alignment in bijection_representatives(6, group, factor_group):
        cross = []
        for a, b in combinations(SIX, 2):
            common, = set(layouts[alignment[a]]) & set(layouts[alignment[b]])
            cross.extend((a, b, c + 6, d + 6) for c, d in common)
        quads = tuple(sorted([*internal, *cross]))
        verify_link(quads)
        yield "distinct", quads


def half_group(internal):
    return tuple(permutation for permutation in octahedron_group()
                 if set(internal) == {tuple(sorted(permutation[x] for x in quad))
                                      for quad in internal})


def map_quads(quads, left, right):
    return tuple(sorted(tuple(sorted(left[x] if x < 6 else right[x - 6] + 6 for x in quad))
                        for quad in quads))


def normalize_links(catalogue, internal):
    """Choose representatives under the two half groups and their interchange."""
    group = half_group(internal)
    pending = set(catalogue)
    while pending:
        seed = min(pending)
        yield seed
        swap = tuple(sorted(tuple(sorted((point + 6) % 12 for point in quad))
                            for quad in seed))
        for left, right in product(group, repeat=2):
            pending.discard(map_quads(seed, left, right))
            pending.discard(map_quads(swap, left, right))


def point_orbit(quads, internal, point):
    """Return the orbit of an old point under the automorphisms of the link."""
    group = half_group(INTERNAL[:internal])
    swapped = tuple(sorted(tuple(sorted((x + 6) % 12 for x in quad)) for quad in quads))
    image = set()
    for left, right in product(group, repeat=2):
        if map_quads(quads, left, right) == quads:
            image.add(left[point] if point < 6 else right[point - 6] + 6)
        if map_quads(swapped, left, right) == quads:
            image.add(right[point] + 6 if point < 6 else left[point - 6])
    return tuple(sorted(image))


def edge_mask(edges):
    return sum(1 << EDGE_INDEX[edge] for edge in edges)


def first_colorings(holes, edge_shadows, counts, group):
    """Choose A-triangle colors up to relabelings on each six-point side."""
    pending_colors = []
    used_edges = [0] * 6
    used_counts = [0] * 6

    def grow(index, stabilizer):
        if index == len(holes):
            yield tuple(pending_colors)
            return
        tried = set()
        shadow = edge_shadows[index]
        for color in SIX:
            if color in tried or used_counts[color] == counts[color] or used_edges[color] & shadow:
                continue
            tried.update(permutation[color] for permutation in stabilizer)
            used_edges[color] ^= shadow
            used_counts[color] += 1
            pending_colors.append(color)
            yield from grow(index + 1, tuple(p for p in stabilizer if p[color] == color))
            pending_colors.pop()
            used_counts[color] -= 1
            used_edges[color] ^= shadow

    hole_index = {triple: i for i, triple in enumerate(holes)}
    domain_actions = tuple(tuple(hole_index[tuple(sorted(p[x] for x in triple))] for triple in holes)
                           for p in group)
    pending = set(grow(0, group))
    while pending:
        seed = min(pending)
        yield seed
        for domain in domain_actions:
            image = [0] * len(holes)
            for i, j in enumerate(domain):
                image[j] = seed[i]
            pending.discard(min(tuple(permutation[x] for x in image) for permutation in group))


def possible_bundles(holes, counts):
    """Index the triangles of a single color by their vertex multiplicities."""
    domain = defaultdict(list)
    for size in sorted(set(counts)):
        for indices in combinations(range(len(holes)), size):
            shadow = {edge for i in indices for edge in combinations(holes[i], 2)}
            if len(shadow) == 3 * size:
                column = tuple(sum(point in holes[i] for i in indices) for point in SIX)
                domain[column].append((mask(indices), edge_mask(shadow), indices))
    return domain


def second_colorings(matrix, bundles):
    """Partition B-triangles among A-colors with the prescribed incidence matrix."""
    choices = tuple(bundles[tuple(row)] for row in matrix)
    order = sorted(SIX, key=lambda a: len(choices[a]))
    selected = [None] * 6

    def grow(index, used):
        if index == 6:
            yield tuple(selected)
            return
        color = order[index]
        for triangular_mask, shadow, indices in choices[color]:
            if used & triangular_mask == 0:
                selected[color] = shadow, indices
                yield from grow(index + 1, used | triangular_mask)

    yield from grow(0, 0)


def cross_matchings(available, forbidden):
    """Assign B-matchings to A-edges, keeping their unions disjoint at each vertex."""
    used = list(forbidden)
    selected = [0] * 15

    def grow(unused):
        if not unused:
            yield tuple(selected)
            return
        best = None
        for i in unused:
            a, b = EDGES[i]
            options = [matching for matching in available[i] if not matching & (used[a] | used[b])]
            if not options:
                return
            if best is None or len(options) < len(best[1]):
                best = i, options
        i, options = best
        a, b = EDGES[i]
        for matching in options:
            used[a] ^= matching
            used[b] ^= matching
            selected[i] = matching
            yield from grow(unused - {i})
            used[a] ^= matching
            used[b] ^= matching

    yield from grow(set(range(15)))


def colored_links(count):
    """Generate the links with at least one mixed rooted quadruple of type 3+1."""
    internal = INTERNAL[:count]
    holes = tuple(sorted(triple for quad in INTERNAL[count:] for triple in combinations(quad, 3)))
    counts = tuple(sum(point in triple for triple in holes) // 3 for point in SIX)
    group = half_group(internal)
    edges = tuple(edge_mask(combinations(triple, 2)) for triple in holes)
    bundles = possible_bundles(holes, counts)
    options = {bits: tuple(edge_mask(row) for row in matchings(tuple(p for p in SIX if bits >> p & 1)))
               for bits in range(64) if bits.bit_count() % 2 == 0}
    rooted = (*internal, *(tuple(p + 6 for p in quad) for quad in internal))
    for colors in first_colorings(holes, edges, counts, group):
        matrix = [[0] * 6 for _ in SIX]
        omitted = [0] * 15
        for triple, b in zip(holes, colors):
            for a in triple:
                matrix[a][b] += 1
            for edge in combinations(triple, 2):
                omitted[EDGE_INDEX[edge]] |= 1 << b
        cross_a = tuple((*triple, b + 6) for triple, b in zip(holes, colors))
        for second in second_colorings(matrix, bundles):
            forbidden = tuple(shadow for shadow, _ in second)
            available = tuple(tuple(m for m in options[63 ^ skip]
                                    if not m & (forbidden[a] | forbidden[b]))
                              for (a, b), skip in zip(EDGES, omitted))
            cross_b = tuple((a, *(p + 6 for p in holes[i]))
                            for a, (_, indices) in enumerate(second) for i in indices)
            for matches in cross_matchings(available, forbidden):
                cross = tuple((*edge, b + 6, c + 6)
                              for edge, matching in zip(EDGES, matches)
                              for j, (b, c) in enumerate(EDGES) if matching >> j & 1)
                quads = tuple(sorted((*rooted, *cross_a, *cross_b, *cross)))
                verify_link(quads)
                yield quads


def representatives(internal):
    catalogue = (quadruples for _, quadruples in links()) if internal == 3 else colored_links(internal)
    return tuple(normalize_links(catalogue, INTERNAL[:internal]))


def catalogue_complement(internal):
    """Ask for a rooted link outside every relabeling of the catalogue."""
    result = Formula()
    leave = {tuple(triple) for start in (0, 6)
             for triple in product(*[(start + offset, start + offset + 1) for offset in (0, 2, 4)])}
    rows = {triple: [] for triple in combinations(OLD, 3) if triple not in leave}
    pure = set(INTERNAL[:internal]) | {tuple(x + 6 for x in quad) for quad in INTERNAL[:internal]}
    used = {triple for quad in pure for triple in combinations(quad, 3)}
    variables = {}
    for quad in combinations(OLD, 4):
        faces = tuple(combinations(quad, 3))
        within_half = quad[-1] < 6 or quad[0] >= 6
        if quad not in pure and (within_half or any(face in used or face in leave for face in faces)):
            continue
        variable = result.variable()
        variables[quad] = variable
        for face in faces:
            rows[face].append(variable)
        if quad in pure:
            result.add(variable)
    for choices in rows.values():
        result.exactly_one(choices)

    group = half_group(INTERNAL[:internal])
    images = set()
    for seed in representatives(internal):
        swapped = tuple(sorted(tuple(sorted((x + 6) % 12 for x in quad)) for quad in seed))
        for left, right in product(group, repeat=2):
            images.add(map_quads(seed, left, right))
            images.add(map_quads(swapped, left, right))
    for missing in sorted(images):
        result.add(*(-variables[quad] for quad in missing))
    return result, len(images)


def extension(quads, count, vertex=None):
    forbidden = {mask(quad) for quad in quads}
    result = Formula()
    choices = []
    rows = defaultdict(list)
    for block in combinations(OLD, 5):
        if vertex is not None and vertex not in block:
            continue
        faces = tuple(mask(face) for face in combinations(block, 4))
        if not forbidden.isdisjoint(faces):
            continue
        variable = result.variable()
        choices.append(mask(block))
        for face in faces:
            rows[face].append(variable)
    assert len(choices) == (384 if vertex is None else 160)
    for traffic in rows.values():
        for a, b in combinations(traffic, 2):
            result.add(-a, -b)
    result.variables = exact_count(
        result.clauses, result.variables, list(range(2, len(choices) + 2)), count)
    return result, choices


def degree51_size127(quads):
    """Encode 76 off-root blocks with old-point degrees 31 or 32."""
    formula, choices = extension(quads, 76)
    high = []
    pairs = {pair: [] for pair in combinations(OLD, 2)}
    rooted_degrees = Counter(pair for quad in quads for pair in combinations(quad, 2))
    for variable, block in enumerate(choices, 2):
        for pair in combinations((point for point in OLD if block >> point & 1), 2):
            pairs[pair].append(variable)
    for point in OLD:
        incident = [variable for variable, block in enumerate(choices, 2) if block >> point & 1]
        formula.variables, flags = count_thresholds(formula.clauses, formula.variables, incident, 33)
        formula.add(flags[30])
        formula.add(-flags[32])
        high.append(flags[31])
    formula.exact_group_sum([[variable] for variable in high], 8)
    for pair, incident in pairs.items():
        limit = 17 - rooted_degrees[pair]
        formula.variables, flags = count_thresholds(formula.clauses, formula.variables, incident, limit + 1)
        formula.add(-flags[limit])
    return formula, choices


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--case", type=int, default=0)
    parser.add_argument("--count", type=int, default=73)
    parser.add_argument("--internal", type=int, default=3, choices=range(4))
    parser.add_argument("--verify-catalogue", action="store_true")
    parser.add_argument("--size127", action="store_true",
                        help="use the degree constraints for a unique degree-51 point in a 127-word code")
    parser.add_argument("--vertex", type=int, choices=OLD,
                        help="restrict the extension to blocks through this old point")
    args = parser.parse_args()
    if args.verify_catalogue:
        formula, image_count = catalogue_complement(args.internal)
        formula.write(args.output)
        print(f"{image_count} labeled links forbidden in {len(formula.clauses)} clauses")
        return
    catalogue = representatives(args.internal)
    if not 0 <= args.case < len(catalogue):
        parser.error(f"case must be between zero and {len(catalogue) - 1}")
    quads = catalogue[args.case]
    if args.size127:
        if args.vertex is not None:
            parser.error("--size127 requires the entire off-root choice set")
        formula, choices = degree51_size127(quads)
    else:
        formula, choices = extension(quads, args.count, args.vertex)
    formula.write(args.output)
    print(f"case {args.case} with {args.internal} internal blocks on each side, {len(catalogue)} cases, "
          f"{len(choices)} choices and {len(formula.clauses)} clauses")


if __name__ == "__main__":
    main()
