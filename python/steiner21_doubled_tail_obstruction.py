"""A local multiplicity obstruction in a group-divisible triple system with pairs."""

from collections import defaultdict
from itertools import combinations, permutations


def forbidden_tail_patterns(groups):
    """Yield systems of lower bounds that force two concrete tails to share a pair."""
    groups = tuple(groups)
    for quad in combinations(groups, 4):
        triples = tuple(combinations(quad, 3))
        for marked in triples:
            yield tuple((triple, 3 if triple == marked else 1) for triple in triples)
    for a, b, c in permutations(groups, 3):
        rest = tuple(g for g in groups if g not in (a, b, c))
        for d, e in combinations(rest, 2):
            for f, g in combinations((x for x in rest if x not in (d, e)), 2):
                yield (
                    (tuple(sorted((a, d, e))), 3),
                    (tuple(sorted((a, d, c))), 1),
                    (tuple(sorted((a, e, c))), 1),
                    (tuple(sorted((a, b, c))), 2),
                    (tuple(sorted((a, b, f))), 1),
                    (tuple(sorted((a, b, g))), 1),
                    (tuple(sorted((b, f, g))), 3),
                )
    for a, b, c, d in permutations(groups, 4):
        if c > d:
            continue
        rest = tuple(g for g in groups if g not in (a, b, c, d))
        for e, f in permutations(rest, 2):
            yield (
                (tuple(sorted((a, c, e))), 3),
                (tuple(sorted((a, e, f))), 1),
                (tuple(sorted((a, b, c))), 1),
                (tuple(sorted((a, d, f))), 3),
                (tuple(sorted((a, b, d))), 1),
                (tuple(sorted((b, c, d))), 3),
            )


def occupied_forbidden_pattern(groups, counts):
    """Return one complete obstruction in a proposed tail projection."""
    return next((pattern for pattern in forbidden_tail_patterns(groups)
                 if all(counts.get(triple, 0) >= lower for triple, lower in pattern)), None)


def forbid_tail_patterns(formula, thresholds, groups, owner):
    """Exclude the forbidden patterns using the projected unary count literals."""
    on_triples = {tuple(group for group in quad if group != owner): flags
                  for (e, quad), flags in thresholds.items() if e == owner}
    # Cache only complete clauses. A partial pattern with an unavailable support cannot occur.
    clauses = set()
    for pattern in forbidden_tail_patterns(group for group in groups if group != owner):
        if not all(triple in on_triples for triple, _ in pattern):
            continue
        clause = tuple(sorted(-on_triples[triple][lower - 1] for triple, lower in pattern))
        if clause not in clauses:
            formula.add(*clause)
            clauses.add(clause)


class _Contradiction(Exception):
    pass


def propagated_tail_obstruction(groups, counts):
    """Return lower bounds whose pair rows force contradictory concrete bit relations."""
    pairs = defaultdict(list)
    for triple, n in counts.items():
        if n:
            for pair in combinations(triple, 2):
                pairs[pair].append((n, triple))
    rows = []
    for pair in combinations(sorted(groups), 2):
        entries = sorted(pairs[pair], reverse=True)
        if sum(n for n, _ in entries) != 4:
            raise ValueError("the tail projection must have weight four on every group pair")
        sizes = tuple(n for n, _ in entries)
        triples = tuple(triple for _, triple in entries)
        required = frozenset((triple, n) for n, triple in entries)
        rows.append((pair, sizes, triples, required))

    relations = defaultdict(list)
    constants = {}

    def connection(left, right):
        pending = [(left, 0, frozenset(), None)]
        while pending:
            symbol, parity, reason, previous = pending.pop()
            if symbol == right:
                return parity, reason
            pending.extend((other, parity ^ sign, reason | why, symbol)
                           for other, sign, why in relations[symbol] if other != previous)
        return None

    def require(left, right, parity, why):
        existing = connection(left, right)
        if existing is not None:
            if existing[0] != parity:
                raise _Contradiction(existing[1] | why)
            return False
        # Only link different components, so there is at most one explanation path.
        relations[left].append((right, parity, why))
        relations[right].append((left, parity, why))
        return True

    def mark(triple, group, why):
        if triple in constants:
            position, reason = constants[triple]
            if position != group:
                raise _Contradiction(reason | why)
            return False
        constants[triple] = group, why
        return True

    def constant_reason(triple, group):
        if triple in constants and constants[triple][0] == group:
            return constants[triple][1]
        return None

    def two_singletons(pair, triple, left, right, why):
        changed = False
        for group, other in (pair, pair[::-1]):
            same = connection((left, group), (right, group))
            if same is not None and same[0] == 0:
                changed |= mark(triple, group, why | same[1])
            reason = constant_reason(triple, group)
            if reason is not None:
                reason |= why
                changed |= require((triple, group), (left, group), 1, reason)
                changed |= require((triple, group), (right, group), 1, reason)
                changed |= require((left, other), (right, other), 1, reason)
        return changed

    def four_singletons(pair, triples, why):
        changed = False
        for left, right in combinations(triples, 2):
            along = [connection((left, group), (right, group)) for group in pair]
            others = tuple(triple for triple in triples if triple not in (left, right))
            for group, path in zip(pair, along):
                if path is None:
                    continue
                sign, reason = path
                reason |= why
                changed |= require((others[0], group), (others[1], group), sign, reason)
                if sign == 0:
                    changed |= require((left, group), (others[0], group), 1, reason)
        return changed

    def separate_singletons(pair, triples):
        changed = False
        for left, right in combinations(triples, 2):
            for group, other in (pair, pair[::-1]):
                path = connection((left, group), (right, group))
                if path is not None and path[0] == 0:
                    # The other bit must differ, regardless of the two remaining pair patterns.
                    why = path[1] | {(left, 1), (right, 1)}
                    changed |= require((left, other), (right, other), 1, why)
        return changed

    try:
        for pair, sizes, triples, why in rows:
            if sizes == (3, 1):
                for group in pair:
                    require((triples[0], group), (triples[1], group), 0, why)
        while True:
            changed = False
            for pair, sizes, triples, why in rows:
                singletons = [triple for n, triple in zip(sizes, triples) if n == 1]
                changed |= separate_singletons(pair, singletons)
                if sizes == (2, 1, 1):
                    changed |= two_singletons(pair, *triples, why)
                elif sizes == (2, 2):
                    left, right = triples
                    for group in pair:
                        for source, target in ((left, right), (right, left)):
                            reason = constant_reason(source, group)
                            if reason is not None:
                                changed |= mark(target, group, why | reason)
                                changed |= require((source, group), (target, group), 1, why | reason)
                elif sizes == (1, 1, 1, 1):
                    changed |= four_singletons(pair, triples, why)
            if not changed:
                return None
    except _Contradiction as conflict:
        return tuple(sorted(conflict.args[0]))


def write_pattern_certificate(pattern, path):
    """Encode only the supports implicated by a local obstruction."""
    from steiner21_doubled_projected_cut_sat import Formula

    degrees = defaultdict(int)
    for triple, lower in pattern:
        for pair in combinations(triple, 2):
            degrees[pair] += lower
    if max(degrees.values()) > 4 or any(not any(degrees[pair] == 4 for pair in combinations(triple, 2))
                                         for triple, _ in pattern):
        raise ValueError("each selected support must belong to a saturated projected pair row")
    formula = Formula()
    concrete_pairs = defaultdict(list)
    for triple, n in pattern:
        selectors = []
        for family in combinations(range(8), n):
            if any((a ^ b).bit_count() < 2 for a, b in combinations(family, 2)):
                continue
            selector = formula.variable()
            selectors.append(selector)
            for word in family:
                points = tuple(2 * group + ((word >> i) & 1) for i, group in enumerate(triple))
                for pair in combinations(points, 2):
                    concrete_pairs[pair].append(selector)
        formula.exactly_one(selectors)
    for candidates in concrete_pairs.values():
        for left, right in combinations(candidates, 2):
            formula.add(-left, -right)
    formula.write(path)


def main():
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(4, 6, 7))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    pattern = next(row for row in forbidden_tail_patterns(range(args.width)) if len(row) == args.width)
    write_pattern_certificate(pattern, args.output)


if __name__ == "__main__":
    main()
