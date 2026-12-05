"""Encode a doubled completion after eliminating fixed projected tail counts."""

import argparse
from itertools import combinations, product
from math import prod
from pathlib import Path

from steiner21_doubled_free_groups import write_formula
from steiner21_doubled_gdd_projection import compatible_profiles, projected_multiplicities
from steiner21_doubled_neighborhood import GROUPS, QUADS, read_scaffold


def reduce_profiles(base, owners, free, require_changed, restrictions, joint_limit, excluded_profiles=None):
    frozen = {quad for quad, owner in owners.items() if owner not in free}
    supports = [[quad for quad in QUADS if e in quad and quad not in base and quad not in frozen] for e in free]
    tables = []
    ids = []
    for owner, quads in zip(free, supports):
        original = tuple(4 if owners.get(quad) == owner else 0 for quad in quads)
        raw = projected_multiplicities(owner, quads)
        if owner in restrictions and not restrictions[owner] <= set(range(len(raw))):
            raise ValueError("profile index outside the raw projected table")
        excluded = excluded_profiles.get(owner, set()) if excluded_profiles else set()
        if not excluded <= set(range(len(raw))):
            raise ValueError("excluded index outside the raw projected table")
        choices = [(index, profile) for index, profile in enumerate(raw)
                   if (not require_changed or profile != original)
                   and (owner not in restrictions or index in restrictions[owner]) and index not in excluded]
        ids.append([index for index, _ in choices])
        tables.append([profile for _, profile in choices])

    _, _, domains = compatible_profiles(supports, tables, arc_domains=True)
    tables = [[table[i] for i in domain] for table, domain in zip(tables, domains)]
    ids = [[indices[i] for i in domain] for indices, domain in zip(ids, domains)]
    if prod(map(len, tables)) <= joint_limit:
        _, count, domains = compatible_profiles(supports, tables)
        tables = [[table[i] for i in domain] for table, domain in zip(tables, domains)]
        ids = [[indices[i] for i in domain] for indices, domain in zip(ids, domains)]
    else:
        count = None
    return supports, tables, ids, count


def write_reduced_formula(base, owners, free, output, *, require_changed, restrictions, rank_caps,
                          joint_limit, tails_only=False, profile_tuples=None, family_choices=False,
                          excluded_profiles=None, required_faces=None, metadata=None):
    if profile_tuples is not None:
        tuple_domains = {owner: {row[i] for row in profile_tuples} for i, owner in enumerate(free)}
        restrictions = {owner: choices & restrictions.get(owner, choices) for owner, choices in tuple_domains.items()}
    supports, tables, ids, count = reduce_profiles(base, owners, free, require_changed, restrictions, joint_limit,
                                                   excluded_profiles)
    print("raw profile indices by owner", dict(zip(free, ids)), "joint profile count", count, flush=True)
    if any(not table for table in tables):
        output.write_text("p cnf 0 1\n0\n")
        return {}
    counts = {(owner, quad): {profile[i] for profile in table}
              for owner, quads, table in zip(free, supports, tables) for i, quad in enumerate(quads)}
    tails = write_formula(base, owners, free, output, normalize_frozen_tail=True,
                          tail_counts=counts, rank_caps=rank_caps, tails_only=tails_only,
                          required_faces=required_faces, metadata=metadata)
    original = output.read_text().splitlines()
    variables, clauses = map(int, original[0].split()[2:])
    extra = []
    simultaneous = {}
    profile_literals = {}

    def at_most_one(choices):
        nonlocal variables
        if len(choices) <= 6:
            extra.extend((-a, -b) for a, b in combinations(choices, 2))
        else:
            previous = None
            for selector in choices[:-1]:
                variables += 1
                extra.append((-selector, variables))
                if previous is not None:
                    extra.extend(((-previous, variables), (-selector, -previous)))
                previous = variables
            extra.append((-choices[-1], -previous))

    for owner, quads, table, raw_indices in zip(free, supports, tables, ids):
        selectors = list(range(variables + 1, variables + 1 + len(table)))
        variables += len(table)
        profile_literals.update({(owner, index): literal for index, literal in zip(raw_indices, selectors)})
        extra.append(tuple(selectors))
        at_most_one(selectors)
        for index, quad in enumerate(quads):
            if (owner, quad) not in tails:
                continue
            choices = tails[owner, quad]
            possible = counts[owner, quad]
            states = {}
            families = []
            for count in sorted(possible):
                condition = ()
                if len(possible) > 1:
                    variables += 1
                    states[count] = variables
                    condition = (-variables,)
                else:
                    states[count] = None
                if family_choices:
                    for selection in combinations(range(8), count):
                        if any((u ^ v).bit_count() < 2 for u, v in combinations(selection, 2)):
                            continue
                        variables += 1
                        family = variables
                        families.append(family)
                        extra.extend((-family, choice if i in selection else -choice)
                                     for i, choice in enumerate(choices))
                        if len(possible) > 1:
                            extra.append((-family, states[count]))
                    continue
                extra.extend((*condition, *set_) for set_ in combinations(choices, 9 - count))
                extra.extend((*condition, *(-v for v in set_)) for set_ in combinations(choices, count + 1))
                if count >= 3:
                    extra.extend((*condition, -choices[i], -choices[i ^ 7]) for i in range(4))
                if count == 4:
                    for i, choice in enumerate(choices[1:], 1):
                        matching = -choice if i.bit_count() % 2 else choice
                        extra.extend(((*condition, -choices[0], matching), (*condition, choices[0], -matching)))
            if family_choices:
                extra.append(tuple(families))
                at_most_one(families)
                if len(states) > 1:
                    at_most_one(list(states.values()))
            if len(states) > 1:
                extra.extend((-selector, states[profile[index]]) for selector, profile in zip(selectors, table))
            simultaneous[owner, quad] = states
    for quad in QUADS:
        for e, f in combinations(free, 2):
            if (e, quad) not in simultaneous or (f, quad) not in simultaneous:
                continue
            for (a, x), (b, y) in product(simultaneous[e, quad].items(), simultaneous[f, quad].items()):
                if a + b > 4:
                    extra.append(tuple(-literal for literal in (x, y) if literal is not None))
    if profile_tuples is not None:
        allowed = []
        for row in profile_tuples:
            keys = tuple(zip(free, row))
            if all(key in profile_literals for key in keys):
                variables += 1
                allowed.append(variables)
                extra.extend((-variables, profile_literals[key]) for key in keys)
        extra.append(tuple(allowed))
    with output.open("w") as file:
        print("p cnf", variables, clauses + len(extra), file=file)
        for line in original[1:]:
            print(line, file=file)
        for clause in extra:
            print(*clause, 0, file=file)
    print(variables, "variables", clauses + len(extra), "clauses",
          sum(values == {4} for values in counts.values()), "additional saturated supports",
          sum(values == {0} for values in counts.values()), "removed supports", flush=True)
    return profile_literals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scaffold", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("groups", nargs=4, type=int, choices=GROUPS)
    parser.add_argument("--require-changed", action="store_true")
    parser.add_argument("--profiles", nargs=2, action="append", default=[], metavar=("OWNER", "INDICES"))
    parser.add_argument("--omit-profiles", nargs=2, action="append", default=[], metavar=("OWNER", "INDICES"),
                        help="exclude specified raw profile indices, for example after a tails-only certificate")
    parser.add_argument("--profile-tuples", type=Path,
                        help="restrict to the projected tuples listed in a file, one row of four indices per line")
    parser.add_argument("--rank-caps", action="store_true")
    parser.add_argument("--family-choices", action="store_true",
                        help="choose each legal binary tail family with an explicit selector")
    parser.add_argument("--tails-only", action="store_true",
                        help="enforce exact full-pair links and pack their faces, leaving other faces open")
    parser.add_argument("--required-faces", type=Path,
                        help="require coverage only on the listed transversal face masks")
    parser.add_argument("--joint-limit", type=int, default=500000)
    args = parser.parse_args()
    free = tuple(sorted(args.groups))
    if len(set(free)) != 4 or args.joint_limit < 1:
        parser.error("provide four distinct groups and a positive joint limit")
    try:
        restrictions = {int(owner): set(map(int, indices.split(","))) for owner, indices in args.profiles}
        omitted = {int(owner): set(map(int, indices.split(","))) for owner, indices in args.omit_profiles}
    except ValueError:
        parser.error("provide an owner and one or more comma-separated profile indices")
    if len(restrictions) != len(args.profiles) or len(omitted) != len(args.omit_profiles):
        parser.error("each owner may be restricted only once")
    if not (restrictions.keys() | omitted.keys()) <= set(free):
        parser.error("restricted owners must be free")
    base, owners = read_scaffold(args.scaffold)
    try:
        tuples = (sorted({tuple(map(int, line.split())) for line in args.profile_tuples.read_text().splitlines()
                          if line.strip()}) if args.profile_tuples is not None else None)
    except ValueError:
        parser.error("use only whitespace-separated integer profile indices")
    if tuples is not None and any(len(row) != len(free) for row in tuples):
        parser.error("each profile tuple must use one index per free group")
    try:
        faces = (set(map(int, args.required_faces.read_text().split())) if args.required_faces else None)
    except ValueError:
        parser.error("required faces must be whitespace-separated integer masks")
    if faces is not None and any(not 0 < face < 1 << 20 or face.bit_count() != 4 or
                                 len({point // 2 for point in range(20) if face >> point & 1}) != 4
                                 for face in faces):
        parser.error("each required face must use four distinct doubled groups")
    if faces is not None and args.tails_only:
        parser.error("required face coverage needs transversal blocks")
    write_reduced_formula(base, owners, free, args.output, require_changed=args.require_changed,
                          restrictions=restrictions, rank_caps=args.rank_caps, joint_limit=args.joint_limit,
                          tails_only=args.tails_only, profile_tuples=tuples, family_choices=args.family_choices,
                          excluded_profiles=omitted, required_faces=faces)


if __name__ == "__main__":
    main()
