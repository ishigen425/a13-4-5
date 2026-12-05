"""Check bounds relative to the Brouwer–Etzion 1,113-block packing.

Generators and seeds come from section 2.5 of doi:10.3934/amc.2011.5.417.
The signed integer weights give a separate certificate that uses no
symmetry assumption on the hypothetical completed Steiner system.
"""

from collections import Counter
from itertools import combinations

POINTS = range(21)
CYCLES = (
    ((0, 2, 1, 4, 5, 3, 6), (7, 9, 8, 11, 12, 10, 13), (14, 16, 15, 18, 19, 17, 20)),
    ((0, 2, 4), (1, 3, 5), (7, 9, 11), (8, 10, 12), (14, 16, 18), (15, 17, 19)),
    tuple((point, point + 7, point + 14) for point in range(7)),
)
SEEDS = (
    1922, 186, 3844, 16690, 17464, 16523, 428, 976, 1681, 2691,
    17674, 19465, 17940, 17992, 17157, 18980, 18962, 17700, 17744,
)
SCALE = 10_000
# Ordered by increasing minimal bit mask of the four-set orbit.
WEIGHTS = (
    3489, 10441, 3489, 1904, 4213, -6765, -2836, -6765, 1190, 1904, 2618, 1190,
    -2100, 2618, -2836, -2100, 3104, -265, -265, 5593, -1985, 3541, 5308, 5122,
    -171, 3602, -1985, 5593, 3541, 543, -423, 5122, 5308, -171, -423, 6019,
    3602, 2776, 2776, -919, -98, 2416, -98, 2416, 6599, -1810, 439, 6599,
    439, -1810, 2822, 7345, 2822, 1067, -5473, -5473, 7345, -4371, -1560, 1257,
    2998, 2874, -5933, 2364, 2384, 5285, 1072, 576, 4995, 2327, 4, 820,
    2271, 2271, 2803, 78, -1288, 2925, -4371, 2874, 1257, -1560, 2998, -5933,
    2271, 78, 2271, 576, 4, 2925, 4995, 2364, 1072, -1288, 2384, 820,
    2803, 2327, 5285,
)


def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def masks(size, pool):
    for subset in combinations(pool, size):
        yield sum(1 << point for point in subset)


def permutation(cycles):
    result = [1 << point for point in POINTS]
    for cycle in cycles:
        for previous, following in zip(cycle, (*cycle[1:], cycle[0])):
            result[previous] = 1 << following
    return result


def orbits(size, generators):
    pending = set(masks(size, POINTS))
    result = {}
    while pending:
        first = min(pending)
        seen = {first}
        stack = [first]
        while stack:
            subset = tuple(points(stack.pop()))
            for generator in generators:
                image = sum(generator[point] for point in subset)
                if image not in seen:
                    seen.add(image)
                    stack.append(image)
        pending.difference_update(seen)
        result[first] = seen
    return result


def verify_baseline(block_orbits):
    block_reps = {block: rep for rep, orbit in block_orbits.items() for block in orbit}
    baseline = set().union(*(block_orbits[block_reps[seed]] for seed in SEEDS))
    faces = [face for block in baseline for face in masks(4, points(block))]
    if len(baseline) != 1113 or len(set(faces)) != len(faces):
        raise ValueError("the published packing was not reconstructed")
    return baseline


def verify_overlap_bound(face_orbits, baseline):
    # For each possible 5-set, its face weights sum to at least SCALE if it
    # belongs to the baseline, and to at least 0 otherwise. Exact coverage
    # adds up these inequalities without repeating any four-set weight.
    weights = {
        face: weight
        for rep, weight in zip(sorted(face_orbits), WEIGHTS, strict=True)
        for face in face_orbits[rep]
    }
    for block in masks(5, POINTS):
        required = SCALE if block in baseline else 0
        if sum(weights[face] for face in masks(4, points(block))) < required:
            raise ValueError(f"weight inequality fails at block mask {block}")
    retained = sum(weights.values()) // SCALE
    return retained, len(baseline) - retained


def degree_counts(faces, subset_size):
    return Counter(subset for face in faces for subset in masks(subset_size, points(face)))


def verify_invariant_bound(face_orbits, block_orbits):
    short_faces = set().union(*(faces for faces in face_orbits.values() if len(faces) == 21))
    long_faces = [faces for faces in face_orbits.values() if len(faces) == 63]
    if len(short_faces) != 126 or len(long_faces) != 93 or len(face_orbits) != 99:
        raise ValueError("unexpected four-set orbit sizes")

    short_block_covers = []
    for orbit in block_orbits.values():
        covered = {face for block in orbit for face in masks(4, points(block))}
        if len(covered) != 5 * len(orbit):
            continue
        if len(orbit) == 21:
            short_block_covers.append(covered)
        elif len(orbit) != 63 or covered & short_faces:
            raise ValueError("unexpected eligible large orbit")
    if len(short_block_covers) != 6 or any(
        len(a | b | c) == len(a) + len(b) + len(c)
        for a, b, c in combinations(short_block_covers, 3)
    ):
        raise ValueError("three admissible short orbits can coexist")

    # A packing with any 18 of the long block orbits can discard its other
    # blocks. Its leave then consists of all short four-set orbits and
    # exactly three long four-set orbits.
    def odd_triples(faces):
        return {triple for triple, degree in degree_counts(faces, 3).items() if degree % 2}

    base = odd_triples(short_faces)
    signatures = [odd_triples(faces) for faces in long_faces]
    survivors = 0
    for i, j, k in combinations(range(len(long_faces)), 3):
        if base ^ signatures[i] ^ signatures[j] ^ signatures[k]:
            continue
        survivors += 1
        leave = short_faces | long_faces[i] | long_faces[j] | long_faces[k]
        if all(degree % 3 == 0 for degree in degree_counts(leave, 2).values()):
            raise ValueError("an 18-orbit leave passes the divisibility checks")
    return 17 * 63 + 2 * 21, survivors


def main():
    generators = tuple(permutation(cycles) for cycles in CYCLES)
    face_orbits = orbits(4, generators)
    block_orbits = orbits(5, generators)
    baseline = verify_baseline(block_orbits)
    retained, changed = verify_overlap_bound(face_orbits, baseline)
    bound, survivors = verify_invariant_bound(face_orbits, block_orbits)
    print(f"Verified packing: {len(baseline)} blocks")
    print(f"Any S(4,5,21) retains at most {retained}, removing at least {changed}")
    print(f"Group-invariant maximum: {bound}. Triple parity left {survivors} leaves, all excluded by pair divisibility.")


if __name__ == "__main__":
    main()
