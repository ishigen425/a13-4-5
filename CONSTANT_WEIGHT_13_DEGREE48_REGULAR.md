# Regular and near-regular degree-48 points

In a 124-word packing, call a point regular if it belongs to 48 blocks
and each of its 12 incident pairs belongs to 16 blocks. If size 124 is
impossible with a point of degree at least 49, then every degree-48
point has a maximal link. An addable quadruple through such a point
gives a new block through it. The four four-faces through the point
are uncovered, so at most one old block, covering the fifth four-face,
needs to be deleted. With no blocker we may delete any old block
avoiding the point. Either way the result has size 124 and a
degree-49 point.

The computation below excludes two regular points with maximal links
in a 124-word packing. The other points may have any degrees from 45
through 48. The lower bound 45 is the shortening bound already used in
the [size-125 analysis](CONSTANT_WEIGHT_13_UPPER_125.md).

## Link catalogue

Deleting a regular point from its 48 blocks gives 48 quadruples on
12 old points with no repeated triple. Its leave is the set of 28
uncovered triples. Each old point is in 7 leave triples, since
55 triples contain it and its 16 quadruples cover 48 of them. Every
old pair is in an even number of leave triples. The link in the leave
at any old point is an even simple graph with 7 edges. Every even
graph decomposes into edge-disjoint simple cycles. Here there is a
7-cycle or there are a triangle and a 4-cycle. The latter can meet
in zero, one or two vertices. With two common vertices, they must
be opposite in the 4-cycle for the cycles to be edge-disjoint. These
four shapes are the initial choices in the leave search. Each has
maximum degree at most 4, so every pair has leave multiplicity at
most 4. Maximality also forbids a four-set all of whose triples lie
in the leave.

The leave search fixes one such graph through the first old point.
At each recursion it chooses a remaining point and enumerates the
edges still needed in its link on the other remaining points. The
number of needed edges equals 7 minus the leave degree accumulated
so far. The edge degrees must correct the current parity at each pair
with the selected point. Already processed points have their entire
links fixed. For points that have never appeared in a processed link,
the labels are interchangeable, so only the first unused labels need
be chosen when a graph first uses anonymous points. This permits at
least one labeling of each leave to reach the end. Adding a triple
that would violate either the degree cap, pair multiplicity cap or
maximality condition prunes that branch.

| Initial shape | Enumerated leaves | Classes fixing the first old point | Classes up to full relabeling |
|---|---:|---:|---:|
| 7-cycle | 254,879 | 3,667 | 545 |
| Disjoint triangle and 4-cycle | 260,216 | 1,085 | 459 |
| One common vertex | 10,881 | 674 | 263 |
| Two common vertices | 72 | 2 | 2 |

The full relabeling column can count the same class in several rows,
since different points of one leave may have different link shapes.
After combining the rows there are 545 distinct classes. Decomposing
each complement into quadruples gives 156 labeled decompositions and
139 link representatives after reduction by leave automorphisms.
The [catalogue](python/a13_witnesses/degree48-regular-links.txt) stores
the quadruple masks, one link per line.

## Completion search

Two regular roots belong to 16 common blocks. Their link at the pair
is the same system of 16 triples on the other 11 points, up to
relabeling. The 32 remaining quadruples in each link are the blocks
through that root only. The search groups the catalogue by the common
triple systems of size 16, tries all relative images of the two
quadruple families under automorphisms of their triple system, and
requires these families to be disjoint. For each choice it searches
for the 44 blocks avoiding both roots, with the prescribed degree
interval and pair upper bound. The search compared 47,580 relative
pairs, retained 552 disjoint pairs and visited 77,443 tail search
nodes. No completion exists.

## Two near-regular points

Call a degree-48 point near-regular if exactly one pair through it
has degree 17. The degrees of its remaining pairs are ten 16s and
one 15, since the sum of all twelve pair degrees is 192. The
[near-regular link catalogue](CONSTANT_WEIGHT_13_UNIQUE49_124.md)
has 897 maximal link representatives. Two near-regular points can
meet at pair degree 15, 16 or 17. The same completion search rules
out all three choices in a size-124 packing when both links are
maximal.

| Pair degree | Relative pairs | Disjoint pairs | Tail nodes |
|---|---:|---:|---:|
| 15 | 5,372 | 27 | 1,557 |
| 16 | 3,994,739 | 42,808 | 6,662,057 |
| 17 | 1,073,042 | 14,481 | 4,921,720 |

After excluding larger point degrees, any size-124 packing has at
least nine degree-48 points because \(13\cdot48-5\cdot124=4\).
If a degree-48 point has no pair of degree 17, its twelve pair
degrees sum to \(4\cdot48=12\cdot16\), forcing regularity. At most
one degree-48 point is regular and at most one is near-regular, so
at least seven degree-48 points each lie in at least two pairs of
degree 17. Among these points some pair has degree 16 or 17.
Otherwise, if there are at least eight such points, the pair
deficits relative to 17 through any one point sum to at least 14,
exceeding the total deficit \(12\cdot17-4\cdot48=12\). If there
are exactly seven, the six other points in the group use the entire
deficit budget of 12. Every point outside the group must then meet
each of those seven points at pair degree 17. One outside point
must be regular, since there are at least nine degree-48 points and
at most one is near-regular. This is impossible.

## Replay

```sh
set -eu
work=.lake/a13/degree48-replay
mkdir -p "$work"
g++ -O3 -std=c++20 python/a13_degree48_regular_leaves.cpp -o "$work/leaves"
g++ -O3 -std=c++20 python/a13_degree48_regular_orbits.cpp -o "$work/orbits"
g++ -O3 -std=c++20 python/a13_high_link_enumerate.cpp -o "$work/decompose"
g++ -O3 -std=c++20 python/a13_degree49_join.cpp -o "$work/join"
for shape in 1 2 3 4; do
  "$work/leaves" "$shape" 3600 "$work/regular-$shape.raw" --maximal \
    > "$work/regular-$shape.log"
  rg -q "^shape $shape exact " "$work/regular-$shape.log"
  "$work/orbits" "$shape" "$work/regular-$shape.raw" "$work/regular-$shape.rooted" \
    > "$work/regular-$shape.orbit.log"
done
python3 -B python/a13_degree48_regular.py leaves "$work"
"$work/decompose" "$work/regular.canonical" '*' 400000 --write-labeled \
  > "$work/regular.labeled" 2> "$work/regular.labeled.log"
python3 -B python/a13_degree48_regular.py links "$work"
cmp "$work/regular.reps" python/a13_witnesses/degree48-regular-links.txt
"$work/join" --degree48 "$work/regular.reps" 0 1 "$work/witness.txt" > "$work/join.log"
test ! -s "$work/witness.txt"
rg '^UNSAT 124 pairs 47580 disjoint 552 too few blocks 0 tail nodes 77443$' "$work/join.log"
near=python/a13_witnesses/degree48-near-regular-links.txt
for pair in 15 16 17; do
  "$work/join" --degree48 "$near" 0 1 "$work/near-$pair.witness" "$pair" "$pair" \
    > "$work/near-$pair.log"
  test ! -s "$work/near-$pair.witness"
  rg '^UNSAT 124 ' "$work/near-$pair.log"
done
```
