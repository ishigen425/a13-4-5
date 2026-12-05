# The degree-49 link catalogue

Fix a point of degree 49 in a packing of five-sets on 13 points.
Removing the point from its blocks gives 49 quadruples on 12 old
points. Their uncovered triples form a leave of size 24. For an
old point \(i\), write \(\beta_i=17-d_{pi}\), with \(d_{pi}\) the
number of blocks through the fixed point and \(i\). The pair bound
gives \(\beta_i\ge0\), and \(\sum_i\beta_i=8\). The degree of
\(i\) in the leave is \(4+3\beta_i\). Every old pair has even
degree in the leave because a rooted quadruple covers two triples
through each of its pairs.

For a point with \(\beta_i=0\), its link in the leave is a simple
even graph of four edges and therefore a four-cycle. The
[leave enumerator](python/a13_degree49_leaves.cpp) considers all
22 partitions of eight. For a fixed partition, it assigns a
four-cycle to each point of deficit zero. Previously assigned
cycles impose the same triples through the two vertices, so a
cycle can eliminate all inconsistent options at other vertices.
A branch needs only one cycle up to relabeling points in the same
deficit class that have never appeared in an assigned cycle.
Those labels remain interchangeable because all their relations
to the assigned cycles are empty. The enumerator uses the first
unused labels in each class and takes one cycle for each cyclic
ordering of the resulting known labels and anonymous classes,
up to rotation and reversal.

After the cycles are assigned, the remaining triples use only
positive-deficit points. For each vertex \(v\) still to be assigned,
the missing triples through it are a simple graph on the other
unassigned positive-deficit points. Its number of edges is the
remaining degree at \(v\). The parity of the degree at \(w\) is the
current parity of the pair \(vw\) in the partially filled leave.
The enumerator tries every graph satisfying these two conditions,
updates the remaining vertex degrees and pair parities, and
continues on the other vertices. There are at most seven vertices
in any of these graphs. This procedure lists all necessary
leaves up to relabeling. The [normalizer](python/a13_degree49_links.py)
validates each leave and identifies the remaining isomorphisms.

The [decomposition search](python/a13_high_link_enumerate.cpp) then
searches for an exact cover of the other 196 triples by quadruples.
For each uncovered triple it tries every currently compatible
quadruple through it. The normalizer verifies every link against
its leave and takes one representative from each orbit under
the full automorphism group of that leave. A quadruple is addable
exactly when its four triples lie in the leave. The maximal
representatives omit every leave with an addable quadruple.

| Nonzero deficits | Even leaves | Leaves with a decomposition | Labeled decompositions | Link representatives | Maximal link representatives |
| --- | ---: | ---: | ---: | ---: | ---: |
| 332 | 2 | 2 | 216 | 7 | 7 |
| 3311 | 57 | 4 | 96 | 12 | 12 |
| 3221 | 53 | 6 | 152 | 20 | 20 |
| 32111 | 284 | 0 | 0 | 0 | 0 |
| 311111 | 117 | 1 | 2 | 1 | 1 |
| 2222 | 34 | 16 | 288 | 34 | 29 |
| 22211 | 357 | 46 | 629 | 119 | 44 |
| 221111 | 1,787 | 318 | 23,219 | 2,150 | 304 |
| 2111111 | 1,563 | 349 | 11,116 | 2,176 | 477 |
| 11111111 | 583 | 218 | 16,481 | 1,391 | 485 |
| Total | 4,837 | 960 | 52,199 | 5,910 | 1,379 |

All twelve other deficit profiles gave no even leave. In particular,
every degree-49 point has pair degree at least 14 with each other
point. All catalogue searches exhausted. The counts and the
catalogue completeness use exhaustive native enumeration.
[Audit](python/a13_degree49_audit.txt) ·
[Maximal link masks](python/a13_witnesses/degree49-maximal-links.txt)

## Choosing two points in a large packing

Suppose all degrees are at most 49. At size 126, at least six points
have degree 49 because the incidence sum is 630. At each degree-49
point the sum of pair deficits is eight. A set of six such points
has internal pair-deficit sum at most 24, whereas its fifteen
pairs would contribute at least 30 if every deficit were at
least two. Some two degree-49 points thus have pair degree 16 or 17.

At size 125, at least one point has degree 49 and at least six
other points have degree 48 or 49. Indeed, if there are \(h\)
degree-49 points, the sum of deficits below 48 on the lower-degree
points is \(h-1\), because \(5\cdot125=13\cdot48+1\). Hence any
degree-49 point has at least \(\max(h-1,13-h)\) other points of
degree at least 48. Its pair-deficit sum of eight then forces
pair degree at least 16 with one of them. When \(h\le4\), at
least nine other points have degree at least 48 and one such
pair has degree 17. When \(h\ge6\) the same six-point argument
as at size 126 finds a pair of degree-49 points sharing at least
16 blocks. [Lean arithmetic](A13Packing/A13Structure.lean)

When there is exactly one degree-49 point at size 125, every
other point has degree 48. For any fixed link at the degree-49
point, the number of off-root blocks through an old point \(q\) is
then exactly \(31+\beta_q\). An old pair with rooted replication
\(\rho\) can occur in at most \(\min(13,17-\rho)\) off-root blocks.
The independent cap of 13 holds because the off-root pair link
packs triangles on ten points. Each of those ten points meets
at most four link triangles, giving at most 40 triangle incidences.

## Replay

~~~sh
set -eu
export LC_ALL=C
work=.lake/a13/replay-degree49
mkdir -p "$work"
g++ -O3 -std=c++20 python/a13_degree49_leaves.cpp -o "$work/leaves"
g++ -O3 -std=c++20 python/a13_high_link_enumerate.cpp -o "$work/decompose"
for profile in $(awk '$1 !~ /^#/ {print $1}' python/a13_degree49_audit.txt); do
  "$work/leaves" "$profile" 0 "$work/degree49-$profile.txt" > "$work/degree49-$profile.log"
  python3 -B python/a13_degree49_links.py leaves "$work" "$profile"
  if test -s "$work/$profile.canonical"; then
    "$work/decompose" "$work/$profile.canonical" '*' 400000 --write-labeled \
      > "$work/$profile.labeled" 2> "$work/$profile.labeled.log"
    python3 -B python/a13_degree49_links.py links "$work" "$profile"
  fi
done
cat "$work"/*.maximal.reps > "$work/maximal.txt"
cmp "$work/maximal.txt" python/a13_witnesses/degree49-maximal-links.txt
~~~
