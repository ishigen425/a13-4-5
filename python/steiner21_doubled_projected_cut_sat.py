"""Encode exact transversal counts and conditional parity bounds for a doubled case."""

import argparse
from itertools import combinations, product
from pathlib import Path

from steiner21_doubled_balanced_cut import (
    WITNESSES, bound_by_owner_split, bound_joint_profiles, bound_profiles, cut_windows, transversal_capacity,
)
from steiner21_doubled_face_hall import hall_bounds
from steiner21_doubled_gdd_projection import compatible_profiles
from steiner21_doubled_neighborhood import GROUPS, QUADS, read_scaffold
from steiner21_doubled_profile_reduction import reduce_profiles
from steiner21_doubled_tail_obstruction import forbid_tail_patterns

TRUE = 1
FALSE = -1


class Formula:
    def __init__(self):
        self.variables = 1
        self.clauses = [(TRUE,)]

    def variable(self):
        self.variables += 1
        return self.variables

    def add(self, *literals):
        row = tuple(literal for literal in literals if literal != FALSE)
        if TRUE not in row:
            self.clauses.append(row)

    def exactly_one(self, choices):
        self.add(*choices)
        seen = FALSE
        for choice in choices[:-1]:
            next_seen = self.variable()
            self.add(-seen, next_seen)
            self.add(-choice, next_seen)
            self.add(-seen, -choice)
            seen = next_seen
        if choices:
            self.add(-seen, -choices[-1])

    def observed(self, choices, values, threshold):
        yes = [choice for choice, value in zip(choices, values) if threshold <= value]
        no = [choice for choice, value in zip(choices, values) if threshold > value]
        if not yes:
            return FALSE
        if not no:
            return TRUE
        literal = self.variable()
        short = yes if len(yes) <= len(no) else no
        sign = literal if short is yes else -literal
        self.add(-sign, *short)
        for choice in short:
            self.add(-choice, sign)
        return literal

    def exact_sum(self, terms, target):
        target -= sum(weight for literal, weight in terms if literal == TRUE)
        terms = [(literal, weight) for literal, weight in terms if abs(literal) != TRUE]
        capacity = sum(weight for _, weight in terms)
        if not 0 <= target <= capacity:
            self.add()
            return
        if target > capacity - target:
            target = capacity - target
            terms = [(-literal, weight) for literal, weight in terms]
        if target == 0:
            for literal, _ in terms:
                self.add(-literal)
            return
        previous = [TRUE] + [FALSE] * (target + 1)
        reachable = 0
        for literal, weight in terms:
            reachable += weight
            current = [TRUE]
            for count in range(1, min(reachable, target + 1) + 1):
                here = self.variable()
                same = previous[count]
                below = previous[max(0, count - weight)]
                self.add(-same, here)
                self.add(-literal, -below, here)
                self.add(-here, same, literal)
                self.add(-here, same, below)
                current.append(here)
            previous = current + [FALSE] * (target + 2 - len(current))
        self.add(previous[target])
        self.add(-previous[target + 1])

    def at_most_support_sum(self, counts, bound):
        suffix = [0] * (len(counts) + 1)
        for pos in range(len(counts) - 1, -1, -1):
            suffix[pos] = suffix[pos + 1] + len(counts[pos])

        def forbid(pos, left, picked):
            if left == 0:
                self.add(*picked)
                return
            for count in range(max(0, left - suffix[pos + 1]), min(left, len(counts[pos])) + 1):
                forbid(pos + 1, left - count, (*picked, -counts[pos][count - 1]) if count else picked)

        if bound < suffix[0]:
            forbid(0, bound + 1, ())

    def exact_group_sum(self, groups, target):
        """Combine monotone count thresholds with a truncated unary totalizer."""
        target -= sum(flag == TRUE for group in groups for flag in group)
        groups = [tuple(flag for flag in group if abs(flag) != TRUE) for group in groups]
        capacity = sum(map(len, groups))
        if not 0 <= target <= capacity:
            self.add()
            return
        if target > capacity - target:
            target = capacity - target
            groups = [tuple(-flag for flag in reversed(group)) for group in groups]
        if target == 0:
            for group in groups:
                if group:
                    self.add(-group[0])
            return
        limit = target + 1
        pending = [group[:limit] for group in groups if group]
        while len(pending) > 1:
            pending.sort(key=len)
            a, b = pending[:2]
            joined = tuple(self.variable() for _ in range(min(limit, len(a) + len(b))))
            left = (TRUE, *a, FALSE)
            right = (TRUE, *b, FALSE)
            for i in range(len(a) + 1):
                for j in range(min(len(b), len(joined) - i) + 1):
                    if i + j:
                        self.add(-left[i], -right[j], joined[i + j - 1])
                    if i + j < len(joined):
                        self.add(left[i + 1], right[j + 1], -joined[i + j])
            pending = [*pending[2:], joined]
        total = pending[0]
        self.add(total[target - 1])
        if len(total) > target:
            self.add(-total[target])

    def count_parity(self, flags):
        result = self.variable()
        for n, (lower, upper) in enumerate(zip((TRUE, *flags), (*flags, FALSE))):
            self.add(-lower, upper, result if n % 2 else -result)
        return result

    def require_parity(self, literals, odd):
        kept = []
        for literal in literals:
            if abs(literal) == TRUE:
                odd ^= literal == TRUE
            else:
                kept.append(literal)
        parity = FALSE
        for literal in kept:
            if parity == FALSE:
                parity = literal
                continue
            result = self.variable()
            self.add(-parity, -literal, -result)
            self.add(parity, literal, -result)
            self.add(-parity, literal, result)
            self.add(parity, -literal, result)
            parity = result
        self.add(parity if odd else -parity)

    def write(self, path):
        with path.open("w") as file:
            print("p cnf", self.variables, len(self.clauses), file=file)
            for clause in self.clauses:
                print(*clause, 0, file=file)


def filtered_tables(base, owners, free, limit, depth):
    supports, tables, indices, _ = reduce_profiles(base, owners, free, True, {}, 500000)
    if all(tables):
        for step in (
            lambda tables: bound_profiles(base, owners, free, supports, tables),
            lambda tables: compatible_profiles(supports, tables, arc_domains=True)[2],
            lambda tables: bound_joint_profiles(base, owners, free, supports, tables),
            lambda tables: bound_by_owner_split(base, owners, free, supports, tables, limit, depth),
        ):
            domains = step(tables)
            tables = [[table[i] for i in domain] for table, domain in zip(tables, domains)]
            indices = [[row[i] for i in domain] for row, domain in zip(indices, domains)]
            if not all(tables):
                break
    return supports, tables, indices


def build(base, owners, free, supports, tables, *, balanced, almost_saturated, affine_faces=False,
          totalizer=False, direct=False, xor_counts=False, owner_patterns=False, saturated_tails=False,
          metadata=None, require_changes=True):
    formula = Formula()
    if not direct and not all(tables):
        formula.add()
        return formula
    frozen = {quad: owner for quad, owner in owners.items() if owner not in free}
    thresholds = {}
    if direct:
        for owner, quads in zip(free, supports):
            for quad in quads:
                flags = (formula.variable(),) * 4 if saturated_tails else tuple(formula.variable() for _ in range(4))
                thresholds[owner, quad] = flags
                if not saturated_tails:
                    for smaller, larger in zip(flags, flags[1:]):
                        formula.add(-larger, smaller)
            for pair in combinations([group for group in GROUPS if group != owner], 2):
                groups = [thresholds[owner, quad] for quad in quads if set(pair) <= set(quad)]
                if saturated_tails:
                    formula.exactly_one([flags[0] for flags in groups])
                else:
                    formula.exact_group_sum(groups, 4)
            if require_changes:
                formula.add(*(-thresholds[owner, quad][3] for quad in quads if owners.get(quad) == owner))
    else:
        for owner, quads, table in zip(free, supports, tables):
            choices = [formula.variable() for _ in table]
            formula.exactly_one(choices)
            for column, quad in enumerate(quads):
                values = [profile[column] for profile in table]
                thresholds[owner, quad] = tuple(formula.observed(choices, values, k) for k in range(1, 5))

    counts = {}
    quad_transversals = {quad: [] for quad in QUADS}
    parities = {}

    def require_sum(ordinary, doubled, expected):
        if totalizer:
            groups = [*ordinary, *(tuple(flag for flag in flags for _ in range(2)) for flags in doubled)]
            formula.exact_group_sum(groups, expected)
        else:
            terms = [(flag, weight) for groups, weight in ((ordinary, 1), (doubled, 2))
                     for flags in groups for flag in flags]
            formula.exact_sum(terms, expected)
        if xor_counts:
            flags = []
            for source in ordinary:
                if source not in parities:
                    parities[source] = formula.count_parity(source)
                flags.append(parities[source])
            formula.require_parity(flags, bool(expected % 2))

    for support in combinations(GROUPS, 5):
        capacity = transversal_capacity(support, base, frozen)
        used = tuple(formula.variable() for _ in range(capacity))
        counts[support] = used
        for smaller, larger in zip(used, used[1:]):
            formula.add(-larger, smaller)
        quads = tuple(combinations(support, 4))
        for quad in quads:
            quad_transversals[quad].append(used)

        alternatives = []
        for quad in quads:
            options = [(None, 0, TRUE)]
            for owner in free:
                flags = thresholds.get((owner, quad))
                if flags:
                    if flags[3] != FALSE:
                        options.append((owner, 0, flags[3]))
                    if almost_saturated and flags[2] not in (FALSE, flags[3]):
                        options.append((owner, 2, flags[2]))
            alternatives.append(options)
        for conditions in product(*alternatives):
            added = {quad: owner for quad, (owner, _, _) in zip(quads, conditions) if owner is not None}
            if not added:
                continue
            limit = transversal_capacity(support, base, frozen | added) + sum(extras for _, extras, _ in conditions)
            if limit < capacity:
                formula.add(-used[limit], *(-flag for owner, _, flag in conditions if owner is not None))

    for quad in QUADS:
        owners_here = [thresholds[owner, quad] for owner in free if (owner, quad) in thresholds]
        for left, right in combinations(owners_here, 2):
            for a, b in zip(left, reversed(right)):
                formula.add(-a, -b)
        expected = 8 if quad in base or quad in frozen else 16
        require_sum(quad_transversals[quad], owners_here, expected)
    if balanced:
        for left, _, expected, columns in cut_windows(base, owners, free, supports):
            right = tuple(group for group in GROUPS if group not in left)
            groups = [counts[left], counts[right]]
            for owner, quads, positions in zip(free, supports, columns):
                groups.extend(thresholds[owner, quads[i]] for i in positions)
            require_sum(groups, (), expected)
    if affine_faces:
        lengths = {support: len(literals) for support, literals in counts.items()}
        for included, bound in hall_bounds(base, frozen, lengths):
            formula.at_most_support_sum([counts[support] for support in included], bound)
    if owner_patterns:
        for owner in free:
            forbid_tail_patterns(formula, thresholds, GROUPS, owner)
    if metadata is not None:
        metadata.update(tail_counts=thresholds, transversal_counts=counts)
    return formula


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scaffold", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("groups", nargs="+", type=int, choices=GROUPS)
    parser.add_argument("--split-limit", type=int, default=0)
    parser.add_argument("--split-depth", type=int, default=1, choices=(1, 2))
    parser.add_argument("--balanced", action="store_true")
    parser.add_argument("--almost-saturated", action="store_true")
    parser.add_argument("--affine-faces", action="store_true")
    parser.add_argument("--totalizer", action="store_true", help="combine unary count groups directly")
    parser.add_argument("--direct", action="store_true", help="use pair equations in place of enumerated profiles")
    parser.add_argument("--xor-counts", action="store_true", help="add redundant parity equations for exact sums")
    parser.add_argument("--owner-patterns", action="store_true", help="forbid local tail multiplicity obstructions")
    parser.add_argument("--saturated-tails", action="store_true", help="restrict owner multiplicities to zero or four")
    args = parser.parse_args()
    if args.saturated_tails and not args.direct:
        parser.error("saturated tail counts require the direct pair equations")
    free = tuple(sorted(set(args.groups)))
    counts_supported = (4, 5) if args.direct else (4,)
    if len(free) != len(args.groups) or len(free) not in counts_supported or args.split_limit < 0:
        parser.error("provide four distinct groups, or five in the direct model, and a nonnegative split limit")
    if args.scaffold.read_bytes() != (WITNESSES / "doubled-owner-765.txt").read_bytes():
        parser.error("the all-changed restriction uses the recorded doubled scaffold")
    base, owners = read_scaffold(args.scaffold)
    if args.direct:
        if args.split_limit:
            parser.error("the direct model uses no profile filtering")
        supports = [[q for q in QUADS if e in q and q not in base and (q not in owners or owners[q] in free)]
                    for e in free]
        tables, indices = [], []
    else:
        supports, tables, indices = filtered_tables(base, owners, free, args.split_limit, args.split_depth)
    formula = build(base, owners, free, supports, tables, balanced=args.balanced,
                    almost_saturated=args.almost_saturated, affine_faces=args.affine_faces,
                    totalizer=args.totalizer, direct=args.direct, xor_counts=args.xor_counts,
                    owner_patterns=args.owner_patterns, saturated_tails=args.saturated_tails)
    formula.write(args.output)
    print("available supports by owner" if args.direct else "retained profiles by owner",
          dict(zip(free, map(len, supports if args.direct else indices))))
    print(formula.variables, "variables", len(formula.clauses), "clauses")


if __name__ == "__main__":
    main()
