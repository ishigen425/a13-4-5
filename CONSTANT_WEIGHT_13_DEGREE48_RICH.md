# Degree-48 links with two pairs of degree 17

The [regular and near-regular exclusions](CONSTANT_WEIGHT_13_DEGREE48_REGULAR.md)
reduce the case of size 124 to two degree-48 roots sharing 16 or 17
blocks, each incident to at least two pairs of degree 17. The
[degree-49 exclusion](CONSTANT_WEIGHT_13_UNIQUE49_124.md) and
[degree-50 and degree-51 exclusions](CONSTANT_WEIGHT_13_HIGH_LINKS.md)
make every degree-48 link maximal. An insertion could replace its
unique blocker and increase the point's degree to 49.

## Complete point-link catalogue

Fix a root \(a\) of degree 48 and a point \(b\) with pair degree 17
through \(a\). The common link consists of 17 edge-disjoint triangles
on the other 11 points. Their complement in the complete graph has
four edges and all degrees even, hence is a 4-cycle. After fixing the
labels of that cycle, an exhaustive triangle decomposition search
visits 110,713 states and finds 15,120 labeled solutions. They fall
into two isomorphism classes of sizes 5,040 and 10,080, as verified by
the [common-link checker](python/a13_degree48_common17.cpp) against
its [two representatives](python/a13_witnesses/degree48-common17.txt).

The other 31 blocks through \(a\) give quadruples on the 11 ordinary
points. An admissible quadruple contains none of the 17 fixed
triangles, which leaves 194 options. There is a second ordinary point
\(x\) with pair degree 17 through \(a\). It suffices to use one
representative of each point orbit under automorphisms of the common
triangle system. There are four such orbits in each class.

Write \(\rho\) for the number of common triangles through \(x\).
Removing \(x\) from each chosen quadruple through it gives
\(17-\rho\) edge-disjoint triangles on ten points. The available
edge graph starts from the complete graph with the matching of
\(\rho\) common triangle edges removed. If \(\rho=4\), the
decomposition leaves two edges and exactly the two unmatched
vertices have odd leave degree. The two edges must be a path between
them, with eight choices of center. If \(\rho=5\), the leave is an
even graph with four edges, so it is a 4-cycle. There are 370 allowed
4-cycles, since each must avoid the fixed matching. The
[catalogue search](python/a13_degree48_rich.cpp) exhausts all these
triangle decompositions, using only triangles from admissible
quadruples through \(x\). [Lean checks the edge counts](A13Packing/A13Structure.lean).

After fixing those quadruples the search selects the remaining 18 or
19 quadruples avoiding \(x\). Compatibility is intersection at most
two. Each ordinary point must occur in a total of 13 through 17
quadruples of the entire point link, including the fixed common
part. The lower bound follows because at most 35 quadruples can
avoid that point. A packing of quadruples on the other 11 points
has at most four through any pair, at most 13 through any point and
therefore at most 35 in total. For maximality every unselected
admissible quadruple must intersect some chosen quadruple in three
points. A new quadruple containing \(b\) is impossible because the
common link already packs a maximum of 17 triangles.

| Common class | Second-anchor triangle decompositions | Quadruple search nodes | Raw link rows |
|---|---:|---:|---:|
| First | 6,343 | 109,303,797 | 431,160 |
| Second | 6,159 | 97,404,261 | 342,752 |

The [normalizer](python/a13_degree48_rich_normalize.cpp) checks all
rows for valid triple coverage, maximality and at least two points of
degree 17 in the link. It reduces the 541,027 distinct labeled links
to 38,686 up to permutation. The canonical form refines vertex
colors by incidence with leave triples, then branches over all
choices in a selected unresolved color class. The least quadruple
image among the resulting labelings is an isomorphism invariant.

| Number of incident pairs of degree 17 | Link representatives |
|---|---:|
| 2 | 7,082 |
| 3 | 14,421 |
| 4 | 12,674 |
| 5 | 3,370 |
| 6 | 813 |
| 7 | 287 |
| 8 | 39 |

The regenerated catalogue has SHA-256
`3930dfcadd3c3f80be373b3b89aa3fa40e9c9ba3cba381598b4850f9ed0e24c2`.
An independent enumeration of the even leaves followed by all their
quadruple decompositions regenerates the identical catalogue. It
has 1,393,604 normalized leaves and 48,437 labeled decompositions.
[Independent audit](python/a13_degree48_rich_leaf_audit.txt).

## Completion searches

The [join](python/a13_degree49_join.cpp) reroots each catalogue entry
at every eligible point and groups by the resulting common triple
system. For each relative embedding of two links, it selects blocks
avoiding both roots, with the necessary degree and pair bounds.
The `--degree48-forced` option uses the higher-degree exclusion.
If two new quadruples at a root are compatible and both conflict
with just the same chosen root quadruple, replacing that quadruple
with both new ones would raise the root degree. To obstruct this
promotion, both ordinary four-faces of the new blocks must be
covered by other blocks of the packing. The search requires those
coverages.

The `--degree48-projections` mode for common pair degree 17 uses the
possible links at a third point. Call the two roots $a,b$. For each old
point $x$, the fixed blocks containing $x$ and at least one root determine
three families on the ten other old points. The blocks containing both
roots give a matching. Those containing just $a$ or just $b$ give two
separately tagged triple systems. The matching has four or five edges
because the leave of the common link is a four-cycle.

If $x$ has degree 48, its maximal link must occur in one of the regular,
near-regular, and rich catalogues. Marking every pair of labels with a
common matching of at least four edges, in both orders, includes every
possible restriction of this form. The mode uses a relabeling invariant
of the matching and the two tagged triple systems. Vertex colors depend
on incidences and pair overlaps, and the invariant sums weights of
colored edges and triangles with their roles preserved. The same value
must occur in the index for any true restriction. Equal hash values can
admit an extra restriction or type, so they only weaken the exclusion.

A missing index entry forces $x$ below degree 48. The total point
deficit is four, so forcing five old points low suffices to reject
an arm pair. The search can also reject if fewer than seven old points
can be high after allowing at most one regular and one near-regular
high point. The full search over pentads avoiding the two roots is
still used for every surviving arm pair.

All 16 pair-degree-17 shards exhausted. They compared 22,491,196,158
relative joins and retained 284,082,024 disjoint choices. The projection
index rejected 275,909,090 of those choices. The tail search visited
1,943,156 nodes and found no completion. [Per-shard audit](python/a13_degree48_join17_audit.txt).

After excluding the case of two rich roots that meet at pair degree
17, the pair-degree-16 search can use `--degree48-16-after17`. Let
\(X\) be the union of the two roots' old neighbors at pair degree
17. A degree-48 point in \(X\) cannot be regular and cannot have a
second incident pair of degree 17. It must be near-regular. There
is at most one such point, and a member of the intersection cannot
be that point. If its pair degree with the other root were below
15, its row would contain too large a deficit to be near-regular.
Every other point of \(X\) has degree below 48. The search uses
these restrictions and the total point deficit of four to tighten
the degree intervals. In particular, if \(|X|=5\), four points of
\(X\) have degree 47 and every other point has degree 48.

The pair-degree-16 search exhausted all 32 shards. It
compared 2,005,617,114 relative joins, retained 23,264,603 disjoint
choices, rejected 7,948,406 of those by the point deficit budget,
and visited 691,600,959 tail nodes with no completion. The two
completed searches exclude a 124-word packing of maximum degree 48.
[Per-shard audit](python/a13_degree48_join16_audit.txt).

## Replay

```sh
set -eu
work=.lake/a13/degree48-rich-replay
mkdir -p "$work"
g++ -O3 -std=c++20 python/a13_degree48_common17.cpp -o "$work/check-common"
g++ -O3 -std=c++20 python/a13_degree48_rich.cpp -o "$work/rich"
g++ -O3 -std=c++20 python/a13_degree48_rich_normalize.cpp -o "$work/normalize"
g++ -O3 -std=c++20 python/a13_degree49_join.cpp -o "$work/join"
common=python/a13_witnesses/degree48-common17.txt
"$work/check-common" "$common"
for case in 1 2; do
  sed -n "${case}p" "$common" | "$work/rich" 2000000000 \
    "$work/anchor-$case.txt" "$case" > "$work/anchor-$case.log"
done
rg '^1 exhausted nodes 109303797 solutions 431160$' "$work/anchor-1.log"
rg '^2 exhausted nodes 97404261 solutions 342752$' "$work/anchor-2.log"
"$work/normalize" "$work/rich.reps" "$work/anchor-1.txt" "$work/anchor-2.txt"
printf '%s  %s\n' 3930dfcadd3c3f80be373b3b89aa3fa40e9c9ba3cba381598b4850f9ed0e24c2 \
  "$work/rich.reps" | sha256sum -c -
```

Each search shard must report `UNSAT` with an empty witness file to
exclude the corresponding case. For example, partition the first
arm representatives into 16 shards. Use the pair-degree-16 mode only
after the pair-degree-17 exclusion.

```sh
regular=python/a13_witnesses/degree48-regular-links.txt
near=python/a13_witnesses/degree48-near-regular-links.txt
for shard in $(seq 0 15); do
  "$work/join" --degree48-projections "$work/rich.reps" "$shard" 16 \
    "$work/17-$shard.witness" "$regular" "$near" > "$work/17-$shard.log"
  rg -q '^UNSAT 124 ' "$work/17-$shard.log"
  test -f "$work/17-$shard.witness"
  test ! -s "$work/17-$shard.witness"
done
for shard in $(seq 0 31); do
  "$work/join" --degree48-16-after17 "$work/rich.reps" "$shard" 32 \
    "$work/16-$shard.witness" > "$work/16-$shard.log"
  rg -q '^UNSAT 124 ' "$work/16-$shard.log"
  test -f "$work/16-$shard.witness"
  test ! -s "$work/16-$shard.witness"
done
for shard in $(seq 0 15); do
  awk -v shard="$shard" '/^pairs excluded by projections / { excluded = $5 }
    /^UNSAT 124 / { print shard, $4, $6, excluded, $10, $13 }' "$work/17-$shard.log"
done > "$work/join17.audit"
for shard in $(seq 0 31); do
  awk -v shard="$shard" '/^pairs excluded by deficit budget / { excluded = $6 }
    /^UNSAT 124 / { print shard, $4, $6, excluded, $13 }' "$work/16-$shard.log"
done > "$work/join16.audit"
rg -v '^#' python/a13_degree48_join17_audit.txt | cmp - "$work/join17.audit"
rg -v '^#' python/a13_degree48_join16_audit.txt | cmp - "$work/join16.audit"
```
