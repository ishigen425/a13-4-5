"""Enumerate four-free projected profiles near the doubled scaffold."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from json import loads
from multiprocessing import get_context
from pathlib import Path
from sys import stderr

from steiner21_doubled_gdd_projection import compatible_profiles, projected_multiplicities
from steiner21_doubled_neighborhood import GROUPS, QUADS, read_scaffold

WITNESSES = Path(__file__).with_name("steiner21_witnesses")


def check_six_supports(owners):
    for owner in GROUPS:
        original = {tuple(g for g in quad if g != owner) for quad, e in owners.items() if e == owner}
        candidates = [set(combinations(triple, 2))
                      for triple in combinations([g for g in GROUPS if g != owner], 3) if triple not in original]
        for size in range(1, 6):
            for affected in combinations(sorted(original), size):
                pairs = {pair for triple in affected for pair in combinations(triple, 2)}
                covered = {pair for triangle in candidates if triangle <= pairs for pair in triangle}
                if covered == pairs:
                    raise ValueError("pair-shadow test does not establish six required supports")


def previous_exclusions():
    cases = {(2, 3, 4, 5), (0, 3, 6, 8), (0, 4, 7, 9)}
    for kind in ("compact", "quotient", "triple"):
        file = WITNESSES / f"doubled-four-free-{kind}-audit.txt"
        rows = [line.split() for line in file.read_text().splitlines()]
        cases.update(tuple(map(int, row[:4])) for row in rows if row[4] == "checked")
    if len(cases) != 119:
        raise ValueError("the baseline must contain 119 distinct exclusions")
    return cases


def remaining_profiles(job):
    base, owners, free, limit = job
    frozen = {quad for quad, owner in owners.items() if owner not in free}
    supports = [[quad for quad in QUADS if e in quad and quad not in base and quad not in frozen] for e in free]
    tables, raw_indices, weights = [], [], []
    for owner, quads in zip(free, supports):
        old = [i for i, quad in enumerate(quads) if owners.get(quad) == owner]
        choices = []
        for index, row in enumerate(projected_multiplicities(owner, quads)):
            distance = 48 - sum(row[i] for i in old)
            if 6 <= distance <= limit - 18:
                choices.append((index, row, distance))
        if not choices:
            return []
        raw_indices.append([index for index, _, _ in choices])
        tables.append([row for _, row, _ in choices])
        weights.append([distance for _, _, distance in choices])
    compatibility, _, domains = compatible_profiles(supports, tables, arc_domains=True)

    def complete(remaining, distance, used):
        if not remaining:
            yield distance, tuple(raw_indices[group][used[group]] for group in range(4))
            return
        group = min(remaining, key=lambda i: len(remaining[i]))
        for index in remaining[group]:
            total = distance + weights[group][index]
            if total + 6 * (len(remaining) - 1) > limit:
                continue
            compatible = {other: [other_index for other_index in domain
                                  if compatibility[group, other][index] >> other_index & 1]
                          for other, domain in remaining.items() if other != group}
            if all(compatible.values()):
                yield from complete(compatible, total, {**used, group: index})

    return [(free, distance, indices) for distance, indices in sorted(complete(dict(enumerate(domains)), 0, {}))]


def check_coverage(records, grouped, split):
    covered = set()
    for key, limit, size, *_ in (line.split() for line in grouped.read_text().splitlines()):
        claimed = {row for row in records if row[0] == key and row[1] <= int(limit)}
        if len(claimed) != int(size):
            raise ValueError(f"grouped audit count differs for {key}")
        covered.update(claimed)
    for key, distance, a, b, c, d, *_ in (line.split() for line in split.read_text().splitlines()):
        covered.add((key, int(distance), *(int(i) for i in (a, b, c, d))))
    if covered != records:
        raise ValueError(f"audit covers {len(covered & records)} of {len(records)} projected tuples")


def check_shell(records, manifest, lower):
    expected = {(key, a, b, c, d) for key, distance, a, b, c, d in records if distance >= lower}
    audited = set()
    for line in manifest.read_text().splitlines():
        certificate = loads(line)
        audited.update((certificate["case"], *row) for row in certificate["profiles"])
    if audited != expected:
        raise ValueError(f"shell audit covers {len(audited & expected)} of {len(expected)} projected tuples")
    return len(expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scaffold", type=Path)
    parser.add_argument("--max-distance", type=int, default=27)
    parser.add_argument("--remaining-baseline", action="store_true")
    parser.add_argument("--check-audit", nargs=2, type=Path, metavar=("GROUPED", "SPLIT"),
                        help="verify that the given manifests cover exactly the regenerated tuples")
    parser.add_argument("--shell-audit", type=Path)
    parser.add_argument("--shell-start", type=int)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    if args.max_distance < 24 or args.workers < 1:
        parser.error("require a distance of at least 24 and a positive worker count")
    if (args.shell_audit is None) != (args.shell_start is None):
        parser.error("provide both the shell manifest and the lower distance")
    base, owners = read_scaffold(args.scaffold)
    check_six_supports(owners)
    if args.remaining_baseline:
        if args.scaffold.read_bytes() != (WITNESSES / "doubled-owner-765.txt").read_bytes():
            parser.error("prior exclusions apply to the recorded doubled scaffold")
        excluded = previous_exclusions()
    else:
        excluded = set()
    jobs = ((base, owners, free, args.max_distance) for free in combinations(GROUPS, 4) if free not in excluded)
    catalogue = set()
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=get_context("fork")) as pool:
        for records in pool.map(remaining_profiles, jobs):
            for free, distance, indices in records:
                key = "".join(map(str, free))
                print(key, distance, *indices, flush=True)
                if args.check_audit or args.shell_audit:
                    catalogue.add((key, distance, *indices))
    if args.check_audit:
        check_coverage(catalogue, *args.check_audit)
        print(f"Audit covers all {len(catalogue)} projected tuples.", file=stderr)
    if args.shell_audit:
        count = check_shell(catalogue, args.shell_audit, args.shell_start)
        print(f"Shell audit covers all {count} projected tuples.", file=stderr)


if __name__ == "__main__":
    main()
