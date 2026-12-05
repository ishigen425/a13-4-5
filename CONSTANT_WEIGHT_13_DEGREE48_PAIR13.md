# Ordinary overlap at a degree-13 pair of maximal degree-48 links

Let two points each lie in 48 blocks of a packing and share 13 blocks.
Their links are four-set packings on 12 labels. In either link, delete
the other point and all 13 blocks through it. The remaining 35 four-sets
pack triples on 11 labels. Reversing the deletion adds 13 blocks through
the deleted point by adjoining it to 13 of the uncovered triples. The
selected triples must each use different pairs. The extension is maximal
exactly when every unselected triple shares a pair with a selected
triple. An additional four-set avoiding the deleted point is already
excluded by optimality of the 35-set packing.

In a 35-set packing on 11 labels, every vertex has degree at most 13.
Its triangle link on ten labels leaves a graph with ten odd degrees,
and hence at least five edges. Counting incidences gives at least one
vertex of degree 13, since $4\cdot35 > 11\cdot12$. At such a vertex
the link leaves six edges. Its degree sequence consists of one 3 and
nine 1s, which gives a three-edge star and three disjoint edges.
The [triangle-link enumerator](python/a13_degree48_pair13.py) decomposes
the complement and takes one representative per automorphism orbit.
There are 144 labeled decompositions in two orbits.

For each representative, the [core search](python/a13_length11_optimal_cores.cpp)
adds 22 compatible quads. The ordinary degree bounds are their local
caps of 13 minus the fixed triangle incidences. These caps sum to 91,
giving a total degree deficit of three for 22 quads. The two searches
find 88 and 85 labeled completions. Canonical relabeling reduces these
to 11 core classes, in agreement with Best's independent classification.
[Best 1977](https://ir.cwi.nl/pub/7433).

There are 711 labeled maximal 13-triple extensions of these cores and
312 resulting degree-48 link classes. Every such link contains at least
three degree-17 points, since all its pair degrees average 16 and one
pair degree is 13.

Orient each of the 312 links at every degree-13 old point. The two links
join only if their common 13-triple systems agree after relabeling and
their ordinary 35-quad families are disjoint. The join checks 712 relative
embeddings in 126 triple classes. The smallest ordinary overlap is three,
so no such pair occurs in a packing, regardless of how many blocks avoid
both points. [C++ join](python/a13_degree49_join.cpp) · [Python overlap enumeration](python/a13_degree48_pair13.py).

In a 124-block packing in which degree-48 links are necessarily maximal,
suppose a degree-48 point $a$ shares 13 blocks with a point $b$ of degree
$48-k$, with $k$ equal to one or two. The link at $b$ cannot accept $k$
mutually compatible insertions all avoiding $a$. Each inserted pentad
has at most one blocker, which is outside the blocks through $b$.
The blockers of different insertions are distinct because their old
four-faces intersect in at most two points and cannot fit in a common
pentad. If there were fewer than $k$ blockers, the replacements would
give more than 124 blocks, which the [size-125 exclusion](CONSTANT_WEIGHT_13_UPPER_125.md)
rules out. The $k$ replacements leave the common triple system unchanged
and promote $b$ to degree 48. In the two maximal links at $a$ before the
exchanges and $b$ after them, the ordinary overlap counts only the
blockers through $a$. There are at most $k$ such blockers, in conflict
with the lower bound of three.

## Replay

```sh
set -eu
work=.lake/a13/degree48-pair13-replay
mkdir -p "$work"
python3 -B python/a13_degree48_pair13.py triangles "$work/triangles.txt"
g++ -std=c++17 -O3 python/a13_length11_optimal_cores.cpp -o "$work/cores"
"$work/cores" < "$work/triangles.txt" > "$work/cores.txt"
python3 -B python/a13_degree48_pair13.py extend "$work/cores.txt" "$work/links.txt"
test "$(sha256sum "$work/links.txt" | cut -d' ' -f1)" = \
  e0214675bb91912c99fb85145322456982e4496f6c64ba4618a2aa29921c724e
python3 -B python/a13_degree48_pair13.py overlaps "$work/links.txt"
g++ -std=c++20 -O3 python/a13_degree49_join.cpp -o "$work/join"
"$work/join" --degree48 "$work/links.txt" 0 1 "$work/witness.txt" 13 13 > "$work/join.log"
rg -x 'UNSAT 124 pairs 712 disjoint 0 too few blocks 0 tail nodes 0' "$work/join.log"
test ! -s "$work/witness.txt"
```
