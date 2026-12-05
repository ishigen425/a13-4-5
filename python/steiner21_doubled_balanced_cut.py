"""Use balanced point partitions to bound projected doubled tail counts."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from math import comb
from multiprocessing import get_context
from pathlib import Path

from steiner21_doubled_gdd_projection import compatible_profiles
from steiner21_doubled_neighborhood import GROUPS, QUADS, read_scaffold
from steiner21_doubled_profile_radius import previous_exclusions
from steiner21_doubled_profile_reduction import reduce_profiles

WITNESSES = Path(__file__).with_name("steiner21_witnesses")


def cut_allowance(base, side):
    """Count outside-apex blocks wholly on either side in a complete system."""
    size = len(side)
    points = 2 * size
    total = 912 - 228 * points + 48 * comb(points, 2) - 8 * comb(points, 3) + comb(points, 4)
    apex_quads = comb(size, 2) + 8 * sum(quad in base for quad in combinations(side, 4))
    return total - apex_quads


def transversal_capacity(support, base, frozen):
    """Bound transversal blocks that have this projected five-group support."""
    bits = {group: 1 << index for index, group in enumerate(support)}
    basis = {}
    used = 0
    for quad in combinations(support, 4):
        if quad not in base and quad not in frozen:
            continue
        owner = frozen.get(quad)
        form = sum(bits[group] for group in quad if group != owner)
        used |= form
        while form:
            pivot = form.bit_length()
            if pivot not in basis:
                basis[pivot] = form
                break
            form ^= basis[pivot]
    # An unrestricted coordinate pairs assignments through the same four-face.
    return 1 << (5 - len(basis) - (used != 31))


def cut_windows(base, owners, free, supports):
    """Yield each cut's free-tail count window and the participating profile positions."""
    frozen = {quad: owner for quad, owner in owners.items() if owner not in free}
    for first in combinations(GROUPS[1:], 4):
        left = (GROUPS[0], *first)
        right = tuple(group for group in GROUPS if group not in left)
        left_quads = set(combinations(left, 4))
        whole_quads = left_quads | set(combinations(right, 4))
        occupied = 4 * len(whole_quads & frozen.keys())
        expected = cut_allowance(base, left)
        capacity = transversal_capacity(left, base, frozen) + transversal_capacity(right, base, frozen)
        indices = [tuple(i for i, quad in enumerate(quads) if quad in whole_quads) for quads in supports]
        yield left, max(0, expected - capacity - occupied), expected - occupied, indices


def bound_profiles(base, owners, free, supports, tables):
    """Keep all profiles that can obey each cut window given the other domains."""
    cuts = [(lower, upper, [[sum(profile[i] for i in columns) for profile in table]
                           for columns, table in zip(indices, tables)])
            for _, lower, upper, indices in cut_windows(base, owners, free, supports)]
    domains = [list(range(len(table))) for table in tables]
    while all(domains):
        changed = False
        for lower, upper, values in cuts:
            minima = [min(group[i] for i in domain) for group, domain in zip(values, domains)]
            maxima = [max(group[i] for i in domain) for group, domain in zip(values, domains)]
            least, most = sum(minima), sum(maxima)
            for j, domain in enumerate(domains):
                retained = [i for i in domain if
                            lower <= most - maxima[j] + values[j][i]
                            and least - minima[j] + values[j][i] <= upper]
                if not retained:
                    domains[j] = []
                    return domains
                if len(retained) < len(domain):
                    domains[j] = retained
                    changed = True
        if not changed:
            break
    return domains


def bound_joint_profiles(base, owners, free, supports, tables, *, count_saturated=False):
    """Propagate total block counts jointly on group cuts and four-group supports."""
    frozen = {quad: owner for quad, owner in owners.items() if owner not in free}
    fives = tuple(combinations(GROUPS, 5))
    support_sets = tuple(set(support) for support in fives)
    minima = [0] * len(fives)
    rank_frozen = frozen.copy()
    if count_saturated:
        for owner, quads, table in zip(free, supports, tables):
            for i, quad in enumerate(quads):
                if table and all(row[i] == 4 for row in table):
                    if quad in rank_frozen:
                        return [[] for _ in tables]
                    rank_frozen[quad] = owner
    maxima = [transversal_capacity(support, base, rank_frozen) for support in fives]
    lookup = [{quad: i for i, quad in enumerate(quads)} for quads in supports]
    domains = [list(range(len(table))) for table in tables]
    constraints = []

    def add_constraint(quads, transversal_indices, target, tail_weight):
        terms = []
        for j, (positions, table) in enumerate(zip(lookup, tables)):
            columns = [positions[quad] for quad in quads if quad in positions]
            if columns:
                scores = tuple(tail_weight * sum(row[i] for i in columns) for row in table)
                terms.append((j, scores))
        constraints.append((target, transversal_indices, terms))

    for quad in QUADS:
        contained = [i for i, support in enumerate(support_sets) if set(quad) <= support]
        add_constraint((quad,), contained, 16 - 8 * (quad in base or quad in frozen), 2)
    for size in (5, 4, 3):
        choices = ([(GROUPS[0], *first) for first in combinations(GROUPS[1:], 4)] if size == 5
                   else combinations(GROUPS, size))
        for left in choices:
            right = tuple(group for group in GROUPS if group not in left)
            quads = set(combinations(left, 4)) | set(combinations(right, 4))
            contained = [i for i, support in enumerate(support_sets) if support.isdisjoint(left)
                         or support.isdisjoint(right)]
            expected = cut_allowance(base, left) - 4 * len(quads & frozen.keys())
            add_constraint(quads, contained, expected, 1)

    while all(domains):
        changed = False
        for expected, transversals, terms in constraints:
            score_sets = [sorted({scores[i] for i in domains[j]}) for j, scores in terms]
            least = sum(minima[i] for i in transversals) + sum(values[0] for values in score_sets)
            most = sum(maxima[i] for i in transversals) + sum(values[-1] for values in score_sets)
            if not least <= expected <= most:
                return [[] for _ in tables]
            for i in transversals:
                lower = max(minima[i], expected - most + maxima[i])
                upper = min(maxima[i], expected - least + minima[i])
                changed |= lower != minima[i] or upper != maxima[i]
                minima[i], maxima[i] = lower, upper
            for (j, scores), values in zip(terms, score_sets):
                lower = expected - most + values[-1]
                upper = expected - least + values[0]
                retained = [i for i in domains[j] if lower <= scores[i] <= upper]
                if not retained:
                    return [[] for _ in tables]
                changed |= len(retained) != len(domains[j])
                domains[j] = retained
        if not changed:
            break
    return domains


def bound_by_owner_split(base, owners, free, supports, tables, limit, depth=1):
    """Fix each profile at a smallest domain and propagate the resulting branch."""
    unassigned = [j for j, table in enumerate(tables) if len(table) > 1]
    pivot = min(unassigned or range(len(tables)), key=lambda j: len(tables[j]))
    if len(tables[pivot]) > limit:
        return [list(range(len(table))) for table in tables]
    retained = [set() for _ in tables]
    for choice in range(len(tables[pivot])):
        active = [list(range(len(table))) if j != pivot else [choice] for j, table in enumerate(tables)]
        while all(active):
            branch = [[table[i] for i in domain] for domain, table in zip(active, tables)]
            _, _, compatible = compatible_profiles(supports, branch, arc_domains=True)
            if not all(compatible):
                break
            reduced = [[table[i] for i in domain] for domain, table in zip(compatible, branch)]
            possible = bound_joint_profiles(base, owners, free, supports, reduced, count_saturated=True)
            if not all(possible):
                break
            narrowed = [[old[kept[i]] for i in domain] for old, kept, domain in zip(active, compatible, possible)]
            if narrowed == active:
                if depth > 1 and any(len(domain) > 1 for domain in active):
                    nested = bound_by_owner_split(base, owners, free, supports, branch, min(12, limit), depth - 1)
                    active = [[old[i] for i in domain] for old, domain in zip(active, nested)]
                for total, current in zip(retained, active):
                    total.update(current)
                break
            active = narrowed
    return list(map(sorted, retained))


def known_excluded_choices():
    known = previous_exclusions() | {(1, 2, 6, 7), (1, 2, 6, 8)}
    for line in (WITNESSES / "doubled-four-free-changed-audit.txt").read_text().splitlines():
        fields = line.split()
        if fields[4] == "checked":
            known.add(tuple(map(int, fields[:4])))
    if len(known) != 125:
        raise ValueError("expected 125 prior whole-choice exclusions")
    return known


def audit_choice(job):
    base, owners, free, joint, split_limit, split_depth = job
    supports, tables, _, _ = reduce_profiles(base, owners, free, True, {}, 500000)
    initial = tuple(map(len, tables))
    allowed = bound_profiles(base, owners, free, supports, tables)
    balanced = [[table[i] for i in domain] for table, domain in zip(tables, allowed)]
    if all(balanced):
        _, _, compatible = compatible_profiles(supports, balanced, arc_domains=True)
        balanced = [[table[i] for i in domain] for table, domain in zip(balanced, compatible)]
    counts = tuple(map(len, balanced))
    if not joint or not all(balanced):
        return free, initial, counts, counts, counts
    possible = bound_joint_profiles(base, owners, free, supports, balanced)
    joint_counts = tuple(map(len, possible))
    if not split_limit or not all(possible):
        return free, initial, counts, joint_counts, joint_counts
    reduced = [[table[i] for i in domain] for domain, table in zip(possible, balanced)]
    split = bound_by_owner_split(base, owners, free, supports, reduced, split_limit, split_depth)
    return free, initial, counts, joint_counts, tuple(map(len, split))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scaffold", type=Path)
    parser.add_argument("--case", action="append", default=[], metavar="DIGITS")
    parser.add_argument("--joint", action="store_true", help="also propagate four-face equations and unequal cuts")
    parser.add_argument("--split-limit", type=int, default=0, metavar="PROFILES",
                        help="branch at a smallest projected domain if it has at most this many profiles")
    parser.add_argument("--split-depth", type=int, default=1, choices=(1, 2),
                        help="branch again inside retained branches with at most twelve profiles")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    fixture = WITNESSES / "doubled-owner-765.txt"
    if fixture.read_bytes() != args.scaffold.read_bytes():
        parser.error("the all-changed reduction uses the recorded scaffold and its three-free certificates")
    universe = set(combinations(GROUPS, 4))
    known = known_excluded_choices()
    try:
        selected = {tuple(map(int, label)) for label in args.case} if args.case else universe - known
    except ValueError:
        parser.error("choose a case with four distinct sorted group digits")
    if not selected <= universe or args.workers < 1:
        parser.error("choose four distinct sorted group digits and a positive worker count")
    if args.split_limit < 0 or (args.split_limit and not args.joint):
        parser.error("use a nonnegative split limit with --joint")
    base, owners = read_scaffold(args.scaffold)
    jobs = ((base, owners, free, args.joint, args.split_limit, args.split_depth)
            for free in sorted(selected))
    excluded = set()
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=get_context("fork")) as pool:
        for free, initial, balanced, joint, split in pool.map(audit_choice, jobs):
            if not all(split):
                excluded.add(free)
            counts = (initial, balanced, joint, split) if args.split_limit else (initial, balanced, joint)
            print("".join(map(str, free)), *counts, "open" if all(split) else "excluded", flush=True)
    print(len(excluded - known), "additional exclusions in", len(selected), "verified choices")


if __name__ == "__main__":
    main()
