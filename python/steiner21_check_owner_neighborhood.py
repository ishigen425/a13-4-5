"""Generate and Lean-check one free-phase LRAT certificate per projected pattern."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from multiprocessing import get_context
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from steiner21_doubled_neighborhood import QUADS, disjoint_triple_systems, group_maps, nearby_patterns
from steiner21_doubled_owners import GROUPS, build_formula, read_scaffold


def checked_certificate(formula, cadical, checker, seconds):
    proof = formula.with_suffix(".lrat")
    solved = run([cadical, "-q", "--lrat", formula, proof], timeout=seconds,
                 capture_output=True, text=True)
    if solved.returncode != 20:
        raise ValueError(f"unexpected solver exit {solved.returncode}: {solved.stdout} {solved.stderr}")
    checked = run([checker, formula, proof], timeout=seconds, check=True,
                  capture_output=True, text=True)
    if "Lean standard library LRAT checker accepted the certificate" not in checked.stdout:
        raise ValueError(f"failed checking: {checked.stdout} {checked.stderr}")
    actions = next(int(line.split()[1]) for line in checked.stdout.splitlines() if line.endswith(" proof actions"))
    return actions, sha256(formula.read_bytes()).hexdigest(), sha256(proof.read_bytes()).hexdigest()


def check_case(job):
    index, groups, removed, pattern, base, cadical, checker, seconds = job
    owners = {quad: owner for owner, mask in enumerate(pattern)
              for i, quad in enumerate(QUADS) if mask >> i & 1}
    with TemporaryDirectory(prefix="steiner-owner-proof-") as directory:
        formula = Path(directory) / f"completion-{index}.cnf"
        with redirect_stdout(StringIO()):
            build_formula(base, owners, formula, variable_base=True)
        return index, groups, removed, *checked_certificate(formula, cadical, checker, seconds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scaffold", type=Path)
    parser.add_argument("--cadical", required=True)
    parser.add_argument("--checker", required=True)
    parser.add_argument("--minimum-changed", type=int, default=0, choices=range(11))
    parser.add_argument("--maximum-changed", type=int, required=True, choices=range(11))
    parser.add_argument("--maximum-removed", type=int, choices=range(121))
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--case-seconds", type=int, default=20)
    args = parser.parse_args()
    if not (args.minimum_changed <= args.maximum_changed and args.workers > 0 and args.case_seconds > 0):
        parser.error("require an ordered range and positive worker and timeout values")
    base, original = read_scaffold(args.scaffold)
    systems = disjoint_triple_systems(base)
    _, transports = group_maps(base)
    patterns = nearby_patterns(systems, transports, original, args.maximum_changed,
                               minimum=args.minimum_changed, maximum_removed=args.maximum_removed)
    reference = tuple(sum(1 << i for i, quad in enumerate(QUADS) if original.get(quad) == group)
                      for group in GROUPS)
    jobs = []
    for i, pattern in enumerate(patterns):
        groups = sum(before != after for before, after in zip(reference, pattern))
        removed = sum((before & ~after).bit_count() for before, after in zip(reference, pattern))
        jobs.append((i, groups, removed, pattern, base, args.cadical, args.checker, args.case_seconds))
    print("case changed removed proof_actions cnf_sha256 lrat_sha256", flush=True)
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=get_context("fork")) as pool:
        for result in pool.map(check_case, jobs):
            print(*result, flush=True)
    print(f"Verified {len(jobs)} projected patterns.")


if __name__ == "__main__":
    main()
