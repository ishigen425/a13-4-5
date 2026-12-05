# Joining high-degree point links

A packing on 13 points consists of five-sets which share no four-set.
The search below excludes every packing of size at least 124 with two
degree-50 points or with a degree-50 and a degree-51 point.
Together with the length-12 shortening bound, these two exclusions give
\(A(13,4,5)\le127\).

## Point links

Write \(d_p\) for the number of blocks containing \(p\) and \(d_{pq}\)
for the number containing both \(p,q\). A pair link packs triangles in
\(K_{11}\). It has at most 17 triangles, because 18 would leave exactly
one edge in an even-degree graph. Put \(\beta_q=17-d_{pq}\) for a
fixed point \(p\). Then \(\sum_{q\ne p}\beta_q=204-4d_p\).
The link of \(p\) packs four-sets on 12 points. Its uncovered triples form
a leave in which each pair has even degree and the degree of \(q\) is
\(4+3\beta_q\).

For degree 50, the positive \(\beta_q\) form a partition of four. The
[canonical leave list](python/a13_witnesses/degree50-leaves.txt) has
0, 0, 7, 7 and 23 classes for the profiles \(4\), \(31\), \(22\),
\(211\) and \(1111\), respectively. Each row gives a label followed
by 20 triple masks. A point with deficit zero has degree four in the
leave, with a four-cycle as its link. Assign these cycles in turn. Two
assigned cycles must give the same triangles through their two vertices.
At each step, vertices outside the already assigned triples that have
deficit zero are interchangeable. It suffices to use the first such
labels and one cycle for each resulting pattern under rotation and reversal.
After every degree-four point is assigned, try all triangles supported on
the positive-deficit points and check their degrees and pair parities.
The Python canonicalizer then identifies leaves under every relabeling.

The local exact-cover search tested every row. It found
no links for profiles \(22\) and \(211\), and found links for 16 of the
23 leaves in profile \(1111\). Consequently every point of degree 50
has pair degree 16 or 17 with every other point. A second pass enumerated
all labeled links by branching on an as-yet-uncovered triple, trying
every allowed four-set through it. All searches reached exhaustion.
Quotienting the 13,344 labelled links by every permutation preserving
the leave gave 217 distinct link representatives. The leave catalogue
is reproducible with the [leave enumerator](python/a13_degree50_leaves.cpp)
and [canonicalization script](python/a13_degree50_leaves.py).

For degree 51, every \(\beta_q=0\). Each vertex link of the 16-triple
leave is a four-cycle. Each connected component is a closed triangulated
surface with four edges and four triangles incident to each vertex.
A component on \(v\) vertices has Euler characteristic \(v/3\).
The characteristic is at most two and \(v\) is a multiple of three with
\(v\ge5\). Hence \(v=6\). Its graph is the complement of a perfect
matching and its eight triangles give an octahedron. The leave is two
disjoint octahedra. The [17 distinct link representatives](python/a13_witnesses/degree51-links.txt)
exhaust the optimal \((12,4,4)\) codes by Östergård's classification.
[Östergård 2012, Table 2](https://www.sciencedirect.com/science/article/pii/S0012365X11002238/pdf#page=5).

## Joining two links

Choose the two designated roots. Distinguish the second root within the
first link and the first root within the second link. After deleting both
roots, the blocks through both reduce to a common partial triple system
on 11 points. The blocks through just one root reduce to four-sets on
those same points.

The search first groups the oriented links by the isomorphism class of
their partial triple system. For a partial isomorphism, each mapped pair
must either be uncovered in both systems or force the image of its unique
third point. Applying that consequence recursively and trying every
possible image for an unmapped point enumerates the required isomorphisms.
Within each class, the search uses one representative for the first
four-set family and tries every relative image of the second under the
automorphisms of the common triple system. The two four-set families must
be disjoint. Their union determines the ordinary five-sets still permitted.

The remaining search selects mutually compatible five-sets, with
intersection at most three. A greedy partition of the current candidate
set into classes of pairwise conflicting five-sets bounds how many can
be selected. The recursion tries the last candidate in the resulting
ordering, branches on including it, and repeats without it. It prunes a
branch only when the blocks already selected plus the bound for the
remaining prefix fall below the target.

| Root degrees | Relative pairs | Disjoint pairs | Distinct core searches | Exact nodes at 124 |
|---|---:|---:|---:|---:|
| 50 and 50 | 2,100,658 | 5,847 | 5,837 | 1,434,676 |
| 50 and 51 | 100,236 | 220 | 219 | 31,459 |

Both runs exhausted the search with no solution at 124. If a larger
packing had the stated roots, ordinary blocks could be discarded to
leave size 124 while preserving the entire two-root subpacking.

## Consequence for 128 blocks

An 80-block zero-shortening has at most 43 blocks through the deleted
point, by the certificates for the two optimal length-12 shortenings.
In a 128-block packing it follows that every point has degree at least
49. The pair-degree bound gives \(4d_p\le12\cdot17\), so every point
has degree at most 51. The degree sum is \(640=13\cdot49+3\).
The only possible profiles are three degree-50 points and ten
degree-49 points, or one degree-51 point, one degree-50 point and eleven
degree-49 points. Each profile contains a forbidden root pair. See the
[shortening argument](CONSTANT_WEIGHT_13.md).

## Near joins and size 127

A size-127 packing with a degree-50 point \(a\) has nine degree-49
points and three degree-48 points. The rooted exclusions allow only
one point with degree at least 50, and an 80-block zero-shortening is
impossible, so the other degrees lie between 48 and 49. Their sum is 585.

Consider a quad that could be added to the link of a degree-49 point
\(b\). The corresponding pentad \(W\) is compatible with every
existing block through \(b\). Any conflict elsewhere must use the
unique four-face \(Q=W\setminus\{b\}\), so there is at most one
block to replace. There must be such a block by the bound of 127.
The replacement would raise \(b\) to degree 50. Unless it removes
\(a\) from the block being replaced, it leaves \(a\) at degree 50
and produces a forbidden pair of degree-50 points. The only option
is a block \(Q\cup\{a\}\) with \(a\notin W\). Augmenting the link
of \(b\) by the quad then gives a catalogue degree-50 link. Its
four-set family shares exactly one quad with the other root's family.

For a degree-48 point \(b\), suppose that two mutually compatible
quads could be added to its link. Each proposed pentad again has a
unique block to replace. If either replacement left \(a\) at degree
50, it would give a degree-49 point with an addable quad, the case
excluded by overlap one. Both proposed pentads therefore avoid \(a\),
and both replacement blocks contain \(a\). Augmenting the link of \(b\)
by both quads gives a catalogue degree-50 link whose family shares
exactly two quads with the other root's family.

The join enumerates the same complete relative embeddings, allowing
exactly the indicated overlap and removing the overlapping blocks
from one family. The union of the two families still gives precisely
the forbidden ordinary four-faces. At 127, overlap one gave 8,826
relative pairs and 7,820 distinct core searches with 107,912 exact
nodes. Overlap two gave 43,438 relative pairs and 36,898 distinct
core searches with 551,984 nodes. Both were exhausted without a
completion. Hence all nine degree-49 links are maximal, and none of
the three degree-48 links accepts two mutually compatible additions.

The pure degree-50 catalogue join also gave no 124-block packing
for each fixed overlap from zero through five. These overlap searches
cover only families obtained by deleting the shared four-sets from
one of two joined degree-50 links.

### Restricting the unique degree-50 root

The degree-51 branch at size 127 is excluded separately.
Therefore the link at the degree-50 point \(a\) of a hypothetical
size-127 code must itself be maximal. If an additional quad \(Q\)
were possible, the pentad \(Q\cup\{a\}\) would be compatible with
all blocks through \(a\). There is at most one blocker elsewhere,
since it must contain \(Q\). No blocker would give size 128. Replacing
the blocker instead would give size 127 with a point of degree 51.
[Degree-51 analysis](STEINER13_OCTAHEDRAL.md).

The [augmentation check](python/a13_high_link_upgrade.py) finds an
additional quad in exactly 166 of the 217 degree-50 links. Each such
quad is unique. The surviving zero-based positions in the replayed
catalogue are 36 through 43, 67 through 98, and 131 through 141.

Four old points have pair degree 16 with \(a\) and eight have pair
degree 17. Since only three old points have degree 48, at least one
of the first four has degree 49 and must lie in 33 off-root blocks.
For catalogue position 40, all four belong to one automorphism orbit.
Fixing point 8 as the required degree-49 point, the local projection
selects 33 off-root blocks through it. It requires their four-faces
to be distinct and their full point link to be maximal after adjoining
the 16 fixed root blocks. The pair degrees through point 8 lie between
14 and 17. For the lower bound, its blocks avoiding another old point
form a four-set packing on 11 points after shortening, of size at most
35. This last upper bound follows by counting through each point and
using the upper bound of 13 triples in a pair packing on 10 points.
A triangle packing on 10 points leaves at least five edges because
all ten leave degrees are odd.

Lean's LRAT checker accepted the refutation of this projection in
249,882 actions. The same test excludes both exceptional point orbits
\(\{8,9\}\) and \(\{10,11\}\) at positions 37 and 38. The four checks
there used 247,438, 264,757, 238,873 and 281,453 proof actions,
respectively. These local certificates independently exclude positions
37, 38 and 40 before requiring any joint completion.

### Joining the degree-50 and degree-49 catalogues

Every packing of size at least 124 has all degrees at most 50 by
the degree-51 exclusion. If it contains a degree-50 point \(a\), the
same one-block exchange as above makes its link maximal. The join
with the [1,379 maximal degree-49 links](CONSTANT_WEIGHT_13_DEGREE49.md)
uses the 51 maximal degree-50 links. Only common pair degrees 16
and 17 are needed because of the degree-50 link classification.

If a degree-49 point \(b\) accompanies \(a\), its link is maximal.
Indeed, adding to its link and replacing its unique blocker, if
present, produces a forbidden pair of high degrees unless the
blocker has extra point \(a\). The latter case augments the link of
\(b\) to a degree-50 catalogue link with exactly one shared quad.
That case was excluded already at size 124 by the pure degree-50
join. With these maximality conditions, the mixed degree-50 and
degree-49 join exhausts 4,257,092 relative embeddings. There are
32,348 disjoint pairs and 32,341 distinct completion instances.
All instances fail at size 124, tested in 21,790,842 exact nodes.
Hence a packing of size at least 124 with a degree-50 point has no
degree-49 point. In particular it has size at most 125, since its
total degree is at most \(50+12\cdot48=626\).

In the same situation, a degree-48 point's link is maximal as well.
If adding to this link were possible, the resulting pentad must
have a blocker with extra point \(a\). Any other blocker, or the
absence of a blocker, yields one of the high-degree pairs already
excluded. The augmented link has degree 49. It must itself be
maximal, because a second addition would give an overlap-two pair
of full degree-50 links. The mixed join with one shared quad then
excludes the original packing. That run checked 102,783 matching
pairs, 102,758 distinct completion instances and 54,244,568 exact
nodes at size 124.

### Excluding degree 50 at size 125

If a size-125 packing contains a degree-50 point \(a\), all its old
points have degree at most 48 by the mixed join. Their total degree is
\(5\cdot125-50=575=12\cdot48-1\). Exactly one old point therefore
has degree 47 and all others have degree 48. Among the four old
points whose pair degree with \(a\) is 16, at least three have degree
48. For each of the 51 maximal degree-50 links, testing exceptional
point orbits with at least two points in their union suffices.

Fix such a degree-48 point \(b\). The search chooses its 32 off-root
blocks from the 168 permitted pentads through it. It also requires
these choices and the fixed blocks through \(a\) to rule out each
potential additional block through \(b\) that avoids \(a\). This is
necessary by the intrinsic maximality proved above. The remaining
43 off-root blocks avoid both points. The search enforces the old
point degree bounds and the pair degree caps. It uses the same
coloring and exact completion method as the degree-50 search at size
127. All 69 point-orbit tasks were exhausted without a packing. The
[audit](python/a13_degree50_size125_audit.txt) records 3,720,108,351
arm search nodes, 14,817 complete arms and 716,247 tail search nodes.
Therefore no packing of size 125 contains a degree-50 point.

### Rooted cases at size 124

With a degree-50 point fixed in a hypothetical 124-word packing,
the 12 old points have degrees between 45 and 48. The lower bound
uses the 80-block shortening exclusion, and the upper bound uses
the mixed join. A degree-48 old point has a maximal link, as shown
above. The 74 blocks avoiding the degree-50 point contribute 370
old-point incidences.

There are two types of tasks for the 51 maximal degree-50 links.

- If an exceptional old point of pair degree 16 has degree 48,
  fix this point. There are 32 off-root blocks through it and 42
  avoiding it. The search takes every exceptional point orbit.
- If none of the four exceptional old points has degree 48, all
  12 off-root degrees are at most 31. Since \(12\cdot31=372\), at
  most two old points have off-root degree less than 31. Some regular
  point of pair degree 17 has off-root degree 31. Testing regular-point
  orbits covering at least three old labels suffices. Its 31 off-root
  blocks leave 43 blocks avoiding both fixed points.

In both types the distinguished old point has degree 48. Its pair
degree with each other old point is at least 13, because removing
the other point from its link leaves at most 35 four-sets on 11
points. The program uses these local pair lower bounds together with
the previous upper bounds. It also requires the known maximal link
to block every potential addition through the distinguished old point,
including proposed pentads through the degree-50 point. For the latter,
if no fixed block already gives a conflict through the old point,
an off-root block through it must cover the proposed ordinary four-face.
[Lean checks the incidence arithmetic](A13Packing/A13Structure.lean).

All 130 exceptional and 110 regular tasks exhausted without a packing.
The search visited 13,944,067,690 arm nodes, checked 427,112 completed
arms, and visited 90,853,213 tail nodes. Thus a 124-block packing cannot
contain a point of degree 50. The exact searches use C++ and Python.
[Per-case audit](python/a13_degree50_size124_audit.txt).

## Replay

Run from the repository root. The intermediate labeled links are
regenerated in the build directory.

```sh
set -eu
export LC_ALL=C
work=.lake/a13/high-links-replay
mkdir -p "$work"
g++ -std=c++20 -O3 python/a13_degree50_leaves.cpp -o "$work/leaves"
for profile in 4 31 22 211 1111; do
  "$work/leaves" "$profile" 300 "$work/degree50-$profile.txt" \
    > "$work/degree50-$profile.log"
done
python3 -B python/a13_degree50_leaves.py "$work" "$work/degree50.canonical"
cmp "$work/degree50.canonical" python/a13_witnesses/degree50-leaves.txt
g++ -std=c++20 -O3 python/a13_high_link_enumerate.cpp -o "$work/enumerate"
g++ -std=c++20 -O3 python/a13_high_link_join.cpp -o "$work/join"
leave=python/a13_witnesses/degree50-leaves.txt
"$work/enumerate" "$leave" '*' 2000000 2> "$work/enumerate.log"
test "$(wc -l < "$work/enumerate.log")" -eq 37
test "$(awk '$5 == "complete" {n++} END {print n}' "$work/enumerate.log")" -eq 37
for label in $(awk '$3 > 0 {print $1}' "$work/enumerate.log"); do
  "$work/enumerate" "$leave" "$label" 2000000 --write \
    > "$work/$label.raw" 2> "$work/$label.log"
  python3 -B python/a13_high_link_reduce.py "$label" "$work/$label.raw" "$work/$label.reps"
done
cat "$work"/*.reps > "$work/degree50.representatives"
test "$(wc -l < "$work/degree50.representatives")" -eq 217
"$work/join" "$work/degree50.representatives" 124 "$work/50-50.txt"
"$work/join" "$work/degree50.representatives" 124 "$work/50-51.txt" \
  python/a13_witnesses/degree51-links.txt
test ! -s "$work/50-50.txt"
test ! -s "$work/50-51.txt"
for overlap in 1 2; do
  "$work/join" "$work/degree50.representatives" 127 "$work/near-$overlap.txt" \
    --overlap "$overlap"
  test ! -s "$work/near-$overlap.txt"
done
```

Lean's LRAT checker also checks the 21 individual exact-cover obstructions
from the degree-50 leave list. The leave enumeration, link classification
and two-root searches above use the C++ and Python programs.

```sh
work=.lake/a13/high-links-replay
python3 -B python/a13_degree50_projection.py "$work"
tar -xJf python/a13_witnesses/degree50-obstructions.tar.xz -C "$work"
for proof in "$work"/*.lrat; do
  lake env lean --run A13Packing/SteinerLRAT.lean "${proof%.lrat}.cnf" "$proof"
done
```

The generated degree-50 representative file has SHA-256
`00a0ace8ce8bd79ed2df55e403774f72f8796a6cc9001258137474fb894c0318`
when the shell uses the C locale to order the numbered files.

~~~sh
set -eu
work=.lake/a13/high-links-replay
python3 -B python/a13_high_link_upgrade.py "$work/degree50.representatives" \
  python/a13_witnesses/degree51-links.txt > "$work/augmentable.txt"
test "$(wc -l < "$work/augmentable.txt")" -eq 166
CADICAL="$(lean --print-prefix)/bin/cadical"
for row in 37:8 37:10 38:8 38:10 40:8; do
  link=${row%:*}
  point=${row#*:}
  case="$work/cap-$link-$point"
  python3 -B python/a13_high_link_caps.py "$work/degree50.representatives" \
    --start "$link" --old "$point" --pairs --cnf "$case.cnf"
  status=0
  "$CADICAL" -q -c 250000 --seed=7109 --lrat "$case.cnf" "$case.lrat" || status=$?
  test "$status" -eq 20
  lake env lean --run A13Packing/SteinerLRAT.lean "$case.cnf" "$case.lrat"
done
~~~

Use the maximal degree-49 catalogue generated by the
[degree-49 replay](CONSTANT_WEIGHT_13_DEGREE49.md).

~~~sh
set -eu
work=.lake/a13/high-links-replay
max49=python/a13_witnesses/degree49-maximal-links.txt
awk 'NR == FNR { augmentable[$1] = 1; next }
     !((FNR - 1) in augmentable)' "$work/augmentable.txt" \
  "$work/degree50.representatives" > "$work/maximal50.representatives"
test "$(wc -l < "$work/maximal50.representatives")" -eq 51
test "$(wc -l < "$max49")" -eq 1379
for overlap in 0 1; do
  "$work/join" "$work/maximal50.representatives" 124 "$work/mixed49-$overlap.txt" \
    "$max49" --other-degree 49 --overlap "$overlap"
  test ! -s "$work/mixed49-$overlap.txt"
done
~~~

~~~sh
set -eu
work=.lake/a13/high-links-replay
rooted="$work/degree50-size125"
mkdir -p "$rooted"
g++ -std=c++17 -O3 python/a13_degree50_join.cpp -o "$rooted/search"
python3 -B python/a13_degree50_join.py "$work/degree50.representatives" \
  "$rooted" --target 125 > "$rooted/plan.txt"
while read -r link point orbit; do
  file="$rooted/root-$link-q$point"
  "$rooted/search" "$point" 750000000 1 125 < "$file.in" > "$file.log"
  read -r root index status arms a cores c tail t < "$file.log"
  test "$status" = UNSAT
  printf '%s %s %s %s %s %s\n' "$link" "$point" "$orbit" "$a" "$c" "$t"
done < "$rooted/plan.txt" > "$rooted/audit.txt"
cmp "$rooted/audit.txt" python/a13_degree50_size125_audit.txt
~~~

The size-124 generator takes all 130 exceptional tasks and adds
110 regular tasks. Each line identifies the root link, the distinguished
old point, and its point orbit. A task counts as exhausted only if its
search reports `UNSAT`.

~~~sh
set -eu
work=.lake/a13/high-links-replay
rooted="$work/degree50-size124"
mkdir -p "$rooted"
g++ -std=c++17 -O3 python/a13_degree50_join.cpp -o "$rooted/search"
python3 -B python/a13_degree50_join.py "$work/degree50.representatives" \
  "$rooted" --target 124 > "$rooted/plan.txt"
test "$(wc -l < "$rooted/plan.txt")" -eq 240
while read -r link point orbit; do
  file="$rooted/root-$link-q$point"
  "$rooted/search" "$point" 1000000000 1 124 < "$file.in" > "$file.log"
  read -r root index status arms a cores c tail t < "$file.log"
  test "$root $index $status" = "root $point UNSAT"
  printf '%s %s %s %s %s %s\n' "$link" "$point" "$orbit" "$a" "$c" "$t"
done < "$rooted/plan.txt" > "$rooted/audit.txt"
cmp "$rooted/audit.txt" python/a13_degree50_size124_audit.txt
~~~
