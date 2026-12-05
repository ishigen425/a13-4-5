# Excluding 125 through 127 words

These exclusions give $A(13,4,5)\le124$. The
[published 123-word construction](CONSTANT_WEIGHT_13.md) remains the
verified lower bound.

For either target, every zero-shortening has at most 79 words.
An 80-word shortening must be one of the two known equivalence classes
and accepts at most 38 words on the deleted coordinate. Consequently
every point has degree at least the target minus 79. Pair degrees are
at most 17, so point degrees are at most 51.

The [degree-51 search](STEINER13_OCTAHEDRAL.md) excludes every code of
size at least 124 containing a point of degree 51. The
[high-degree pair searches](CONSTANT_WEIGHT_13_HIGH_LINKS.md) exclude two
points of degree 50 and a 50/51 pair at these sizes.

## Unique degree 50

At size 127 the other point degrees are nine 49s and three 48s. A
degree-50 link must be maximal. An addable quadruple yields one new
pentad that either can be added or can replace its only possible
blocker. This produces a degree-51 point with the same size or larger.
The complete 217-representative catalogue has 51 nonaugmentable links.

For any of those links, four old points share exactly 16 blocks with
the root, and the other eight share 17. At least one of the four
exceptional points has degree 49, since there are only three
degree-48 points. Fix such an old point $q$. There are 392 admissible
old pentads, of which 168 contain $q$. Select 33 through $q$, then 44
from the remaining 224. Count old point degrees between
$48-d_{ai}$ and $49-d_{ai}$. For any old pair $i,j$, the old-only pair
degree is at most 12 if the rooted triple $aij$ lies in five blocks
and at most 13 otherwise. The 13 bound follows by counting uncovered
graph edges in the length-12 pair link. That graph has ten vertices
of odd degree and at least five edges, so at most thirteen triangles
were used.

The degree-49 link at $q$ must be maximal by the
[overlap-one result](CONSTANT_WEIGHT_13_HIGH_LINKS.md#near-joins-and-size-127).
In particular, all 202 possible old-only insertions at $q$ must be
blocked by a selected pentad through $q$. This restriction does not
require checking proposed blocks that contain the degree-50 root.

For every one of the 51 links, the search considers one representative
of each automorphism orbit of exceptional points. All 130 branches
terminated with no completion. They visited 2,317,421,577 arm nodes,
754 completed arms and 8,750 tail nodes. The input plan verifies
coverage of all four exceptional labels.

At size 126, the twelve old points have degree sum 580, so some
has degree 49. This point's link must be maximal by the overlap-one
bound. The exact [50/49 catalogue join](CONSTANT_WEIGHT_13_HIGH_LINKS.md)
has no completion of size 126.

## Maximum degree 49

Once the degree-50 and degree-51 cases at a given size are excluded,
every degree-49 link must be maximal. An addable quadruple gives a
new pentad through the point, conflicting only with a block on its
ordinary four-face. Replacing that block, or adding and deleting an
ordinary block when there is no conflict, produces a degree-50 point
without reducing the target size.

At size 127 there must be eleven degree-49 points and two degree-48
points. For each degree-49 point, the sum of its pair deficits
$17-d_{ij}$ is eight. If every pair among the eleven points had
a positive deficit, each row would sum to at least ten. Thus some
pair of degree-49 points shares 17 blocks.

At size 126 at least six points have degree 49. Otherwise the total
degree is at most $13\cdot48+5=629$, below 630. If every pair among
the degree-49 points had deficit at least two, each of their rows
would sum to at least ten. Thus some pair of degree-49 points shares
16 or 17 blocks.

The [1,379 maximal degree-49 link representatives](CONSTANT_WEIGHT_13_DEGREE49.md)
generate every ordered local link at such a pair up to relabeling.
The search identifies the common rooted triple systems by isomorphism
and tries every relative image of the two ordinary quadruple families.
The two families must be disjoint. Their union determines the available
ordinary pentads. The final recursion selects an ordinary packing
using the required point-degree bounds and the pair-degree cap of 17.
A greedy partition of its remaining candidates into conflict cliques
bounds the number of candidates that can still be taken, both in total
and through any one point.

| Target | Compared relative pairs | Disjoint pairs | Tail nodes |
|---|---:|---:|---:|
| 127 | 49,978,078 | 326,521 | 3,860,975 |
| 126 | 52,281,176 | 337,691 | 11,329,518 |

Every shard exhausted its search. These searches use C++ and Python.
[Lean checks the degree arithmetic](A13Packing/A13Structure.lean).

## At size 125

The [unique degree-50 search](CONSTANT_WEIGHT_13_HIGH_LINKS.md) excludes
all 69 branches at size 125. The same degree-49 join with every possible
pair degree excludes all 125-word packings with two degree-49 points.
The degree sum 625 leaves one degree-49 point and twelve degree-48 points.

If any degree-48 link allows an insertion, replacing its sole
blocker must lower the existing degree-49 point, since any other
replacement would create a second degree-49 point. The inserted
pentad avoids the original degree-49 point. The two maximal degree-49
links before and after this exchange agree on their common pair link,
and their two ordinary quadruple families intersect in exactly that
ordinary four-face. The overlap-one search tests all relative
embeddings and removes the overlapping quad from one arm. It found
no such completion of size 125. Consequently all thirteen point links
must be maximal in this remaining profile.

| Size-125 search | Relative pairs | Pairs with required overlap | Tail nodes |
|---|---:|---:|---:|
| Disjoint, two degree-49 points | 52,298,997 | 337,744 | 33,921,759 |
| Overlap one, one degree-49 point after deletion | 52,298,997 | 1,338,754 | 100,562,164 |

The remaining size-125 case fixes the degree-49 link in turn to each
of its 1,379 maximal representatives. For each old point $i$, exactly
$48-d_{ai}$ of the selected pentads must contain $i$. As in the degree-50
search, the old-only degree of a pair is at most 12 or 13, according
as its two points occur in no leave triple or in at least one. Choose
an old point $q$ with largest required degree. The 400 admissible old
pentads split into those containing $q$ and those avoiding it. The
search chooses exactly $48-d_{aq}$ from the first set and $76-(48-d_{aq})$
from the second. Any proposed old-only insertion at $q$ that is compatible
with the fixed blocks through $a,q$ must be blocked by a selected pentad
through $q$, since $q$'s link is maximal.

All 1,379 cases exhausted without a completion. The run visited
70,517,335,284 arm nodes, 98,633 completed arms, and 4,861,482 tail
nodes. Every normalized input was regenerated and matched byte for
byte. The [audit](python/a13_degree49_size125_audit.txt) records each
input digest and its terminal counters. This excludes size 125 and
therefore gives $123\le A(13,4,5)\le124$.

## At most one point of degree 49 or more

The disjoint join at size 124 tested 52,298,997 relative pairs and
337,744 disjoint choices, with 105,211,567 tail nodes. It excludes
the case of two maximal degree-49 links at size 124.

Suppose there are two degree-49 points and one of their links admits
an insertion. The resulting pentad either can be added or can replace
its unique possible blocker. It promotes that point to degree 50.
If the other degree-49 point keeps its degree, this contradicts the
50/49 exclusion. Otherwise it drops to degree 48. The new pentad
does not contain the demoted point, so the deleted pentad is an
addable word in that point's new link. This contradicts maximality
of every degree-48 link when a degree-50 point exists, which follows
from the [mixed overlap-one search](CONSTANT_WEIGHT_13_HIGH_LINKS.md).

Thus every 124-word code has at most one point of degree at least 49.
A larger counterexample would have a 124-word subcode preserving all
blocks through two such points. The union of their two block families
has size at most 102.

The size-124 overlap-one join also exhausted all eight shards, comparing
52,298,997 relative pairs, retaining 1,338,754 with overlap one and
visiting 350,239,733 tail nodes. Combined with the
[exclusion of degree 50 at size 124](CONSTANT_WEIGHT_13_HIGH_LINKS.md#rooted-cases-at-size-124),
this forces every degree-48 link in the unique-degree-49 case to
be maximal. Inserting through a degree-48 point would either
create two degree-49 points or move the unique degree-49 point. In the
latter case the two maximal degree-49 links would have the one-quad
overlap just excluded. The degree-49 links are maximal because an
insertion would produce a size-124 packing with degree 50.

### Extending the unique degree-49 link at size 124

The [full mixed-link joins](CONSTANT_WEIGHT_13_UNIQUE49_124.md) exclude
this case. The following rooted search gives a separate reduction.

The twelve old points have total degree 571, five below the sum if
all twelve had degree 48. In each maximal degree-49 representative,
order the automorphism orbits of the old points and consider every
orbit up to and including the one that brings their union to at least
six points. Some point in that union has degree 48. Choose the first
orbit containing such a point. After relabeling within it, its
representative $q$ has degree 48 and every point of an earlier orbit
has degree at most 47. The [incidence arithmetic](A13Packing/A13Unique49.lean)
also gives the lower bound of 13 on pair degrees through $q$ using
the bound of 35 on the part of its link avoiding the other point.

The rooted search fixes the 49 blocks through $a$. It requires $q$'s
link to block every possible insertion, including insertions through
$a$. It uses a second consequence of the exclusion of degree 50.
Suppose two compatible quads $U,V$ in the link of $a$ each conflict
only with the same existing quad $R$. Replacing $R$ by $U,V$ raises
the root degree to 50. If at most one of $U,V$ is covered as a
four-face of an off-root pentad, removing that one pentad, or any
off-root pentad when there is no conflict, produces a size-124 packing
with degree 50. Thus both $U$ and $V$ must be covered by the off-root
packing. The input generator lists all mandatory faces from these
one-to-two replacements. The complete 7,042-case plan spans every
maximal degree-49 link and the indicated old-point orbits.

The search can also use two independently replayable pair exclusions.
Every old degree-48 point must share 17 blocks with at least two points,
by the [mixed joins with regular and near-regular links](CONSTANT_WEIGHT_13_UNIQUE49_124.md).
If two old points have degree 48, their common pair degree is at least
14, by the [pair-degree-13 join](CONSTANT_WEIGHT_13_DEGREE48_PAIR13.md).
Thus a pair of degree 13 through $q$ spends one of the five old-point
deficits on its other endpoint, unless that endpoint is already known
to have degree below 48.

## Replay

Regenerate the 217-representative degree-50 list according to
[the high-link replay](CONSTANT_WEIGHT_13_HIGH_LINKS.md). Use its output
as the first input to the degree-50 join generator. Then run the
rooted size-127 searches and the sharded degree-49 joins.

```sh
set -eu
work=.lake/a13-upper-125-replay
mkdir -p "$work"
g++ -O3 -std=c++17 python/a13_degree50_join.cpp -o "$work/join50"
g++ -O3 -std=c++20 python/a13_degree49_join.cpp -o "$work/join49"
python3 -B python/a13_degree50_join.py \
  .lake/a13/high-links-replay/degree50.representatives "$work" > "$work/plan50"
test "$(wc -l < "$work/plan50")" -eq 130
while read -r link point orbit; do
  "$work/join50" "$point" 250000000 1 < "$work/root-$link-q$point.in" \
    > "$work/root-$link-q$point.log"
  rg -q '^root [0-9]+ UNSAT' "$work/root-$link-q$point.log"
done < "$work/plan50"
links=python/a13_witnesses/degree49-maximal-links.txt
for size in 126 127; do
  for shard in $(seq 0 15); do
    "$work/join49" "$links" "$size" "$shard" 16 "$work/$size-$shard.txt" \
      > "$work/$size-$shard.log"
    rg -q "^UNSAT $size " "$work/$size-$shard.log"
    test ! -s "$work/$size-$shard.txt"
  done
done
for shard in $(seq 0 15); do
  "$work/join49" "$links" 124 "$shard" 16 "$work/124-$shard.txt" \
    > "$work/124-$shard.log"
  rg -q '^UNSAT 124 ' "$work/124-$shard.log"
  test ! -s "$work/124-$shard.txt"
done
for overlap in 0 1; do
  for shard in $(seq 0 11); do
    "$work/join49" "$links" 125 "$shard" 12 "$work/125-$overlap-$shard.txt" "$overlap" \
      > "$work/125-$overlap-$shard.log"
    rg -q '^UNSAT 125 ' "$work/125-$overlap-$shard.log"
    test ! -s "$work/125-$overlap-$shard.txt"
  done
done
for shard in $(seq 0 7); do
  "$work/join49" "$links" 124 "$shard" 8 "$work/124-overlap-$shard.txt" 1 \
    > "$work/124-overlap-$shard.log"
  rg -q '^UNSAT 124 ' "$work/124-overlap-$shard.log"
  test ! -s "$work/124-overlap-$shard.txt"
done
```

Generate the final size-125 cases using the same catalogue. The replay
checks the input digests and the terminal search results against the
recorded audit.

```sh
g++ -O3 -std=c++17 python/a13_degree49_extension.cpp -o "$work/extend49"
python3 -B python/a13_degree49_extension.py "$links" "$work/extend125" \
  > "$work/plan-extend125"
test "$(wc -l < "$work/plan-extend125")" -eq 1379
audit=python/a13_degree49_size125_audit.txt
rg -v '^#' "$audit" | cut -d' ' -f1-3 > "$work/plan-from-audit"
cmp "$work/plan-extend125" "$work/plan-from-audit"
while read -r case point degree digest arms completed tails; do
  case "$case" in \#*) continue ;; esac
  input="$work/extend125/case-$case.in"
  test "$(sha256sum "$input" | cut -d' ' -f1)" = "$digest"
  test "$("$work/extend49" "$point" 125000000 1 < "$input")" = \
    "root $point UNSAT arms $arms cores $completed tail $tails"
done < "$audit"
```

For the size-124 unique-degree-49 branch, generate the old-point cases
with `--target 124`. For each line `case point degree` in the plan,
read `case-$case-q$point.in` and pass `124 1` after the three usual
arguments to enable the two additional pair exclusions. A terminal
`UNKNOWN` status calls for more search budget or finer case splitting.
