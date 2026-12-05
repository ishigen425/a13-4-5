"""Bound joint transversal counts using affine projections onto a common face."""

from itertools import combinations

from steiner21_doubled_neighborhood import GROUPS, QUADS


def projected_kernel(quad, added, base, frozen):
    support = (*quad, added)
    forms = []
    for face in combinations(support, 4):
        face = tuple(sorted(face))
        if face in base or face in frozen:
            owner = frozen.get(face)
            forms.append(sum(1 << i for i, group in enumerate(support) if group in face and group != owner))
    return {value & 15 for value in range(32)
            if all((value & form).bit_count() % 2 == 0 for form in forms)}


def hall_bounds(base, frozen, widths):
    """Yield each proved bound from the six extension supports of each four-support."""
    for quad in QUADS:
        supports = [tuple(sorted((*quad, point))) for point in GROUPS if point not in quad]
        if quad in base or quad in frozen:
            owner = frozen.get(quad)
            form = sum(1 << i for i, group in enumerate(quad) if group != owner)
            ambient = [value for value in range(16) if (value & form).bit_count() % 2 == 0]
        else:
            ambient = list(range(16))
        full = sum(1 << value for value in ambient)
        kernels = [projected_kernel(quad, next(group for group in support if group not in quad), base, frozen)
                   for support in supports]
        kernels_as_masks = [sum(1 << value for value in kernel) for kernel in kernels]
        translates = [{sum(1 << (value ^ shift) for value in kernel) for shift in ambient} for kernel in kernels]
        unions = [{0}] * (1 << len(supports))
        for mask in range(1, len(unions)):
            last = mask.bit_length() - 1
            previous = mask ^ (1 << last)
            if not previous:
                unions[mask] = {kernels_as_masks[last]}
            elif full in unions[previous]:
                unions[mask] = {full}
            else:
                unions[mask] = {a | b for a in unions[previous] for b in translates[last]}
            bound = max(value.bit_count() for value in unions[mask])
            included = [support for i, support in enumerate(supports) if mask >> i & 1]
            if bound < min(len(ambient), sum(widths[support] for support in included)):
                yield tuple(included), bound
