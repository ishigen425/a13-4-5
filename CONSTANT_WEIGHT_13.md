# The exact value of \(A(13,4,5)\)

**\(A(13,4,5)=123\).** In set terms, a packing on 13 points consists
of five-subsets with no repeated four-subset. The
[published 123-word witness](https://aeb.win.tue.nl/codes/cwc/d4/a13.4.5.123H)
is checked in [Lean](A13Packing/ConstantWeight13.lean). The upper bound
uses the published length-12 classification and the exhaustive searches
described below. The November 2026 preprint records the previous range
123–129. [Token graphs of stars, Appendix B](https://arxiv.org/html/2611.11191v1#A2).

## Excluding 124 blocks

It suffices to consider a packing of exactly 124 blocks, since any
larger packing has a subpacking of that size.

1. At most 80 blocks avoid a point, by \(A(12,4,5)=80\). The two
   equivalence classes of size-80 shortenings can extend by at most 43
   blocks through the deleted point, as shown below. Thus at most 79
   blocks avoid any point at size 124, so every point has degree at
   least 45. A pair has degree at most 17 because 18 edge-disjoint
   triangles on the other eleven points would leave one edge in an
   even-degree graph. Summing the pair bound gives maximum point degree
   at most 51.
2. The [degree-51 search](STEINER13_OCTAHEDRAL.md) and the
   [degree-50 searches](CONSTANT_WEIGHT_13_HIGH_LINKS.md#rooted-cases-at-size-124)
   eliminate degrees 51 and 50. The [degree-49 joins](CONSTANT_WEIGHT_13_UPPER_125.md#at-most-one-point-of-degree-49-or-more)
   allow at most one point of degree 49. All 20 shards of the
   [mixed degree-49 and degree-48 joins](CONSTANT_WEIGHT_13_UNIQUE49_124.md)
   eliminate that case too.
3. The degrees now sum to \(5\cdot124=620\), which leaves a total
   deficit of four below degree 48 and forces at least nine degree-48
   points. Each such point has a maximal link, since otherwise it
   could be promoted to degree 49 by exchanging at most one block.
   The [regular and near-regular joins](CONSTANT_WEIGHT_13_DEGREE48_REGULAR.md)
   allow at most one degree-48 point with zero incident pairs of
   degree 17 and at most one with exactly one. Thus at least seven
   degree-48 points meet two or more pairs of degree 17. Two of
   those points share at least 16 blocks by the pair-deficit count.
4. The [complete catalogue and joins](CONSTANT_WEIGHT_13_DEGREE48_RICH.md)
   exhaust both common pair degrees. At degree 17 all 16 shards
   terminate without a packing. At degree 16 all 32 shards terminate
   without a packing, using the exclusion at degree 17.
   [Degree-17 shard audit](python/a13_degree48_join17_audit.txt) ·
   [Degree-16 shard audit](python/a13_degree48_join16_audit.txt).

The intermediate upper bounds through 124 are recorded in the
[size-125 exclusion](CONSTANT_WEIGHT_13_UPPER_125.md).

## Upper bound of 128

Suppose a 129-word code exists. For each of its 13 coordinates, take the
subcode of words that are zero in that coordinate and delete the coordinate.
Each word contributes to eight such shortened codes, yielding $8\cdot129 = 1032$
total memberships. Since $13\cdot79=1027$, at least one shortening
has size at least 80, and it has size exactly 80 because $A(12,4,5)=80$.
The other 49 words are obtained by adjoining the deleted coordinate to
49 four-sets on the remaining 12 points. These four-sets must avoid all
four-faces of the 80-word shortening and cannot share any triple.

Östergård's classification gives exactly two equivalence classes of
80-word $(12,4,5)$ codes under coordinate permutation. The first
representative is Brouwer's listed code. The second is obtained by swapping
coordinates 10 and 11 on one 42-word switching component, using zero-based
indices. Both examples have 80 blocks and satisfy the packing condition.
The second has one pair through exactly ten blocks (points 5 and 11).
The first has no pair with that degree. Thus the samples represent both
classes. [Östergård 2010](https://doi.org/10.1109/TIT.2010.2050922) ·
[Östergård 2012, §2.2 and Table 2](https://www.sciencedirect.com/science/article/pii/S0012365X11002238/pdf#page=5) ·
[Brouwer's 80-word code](https://aeb.win.tue.nl/codes/cwc/d4/a12.4.5.80H).

For each representative, the certificate lists 43 triples that collectively
meet every uncovered four-set by containment. Each eligible four-set in an
extension must contain one of these triples, and each triple can occur in
at most one of the selected four-sets. An extension consequently has at most
43 blocks. This contradicts the required 49. Any larger code would have a
129-word subcode, which establishes the claimed upper bound.

Lean checks the 123-word lower bound, the two representatives and their
distinguishing pair-degree computations, both 43-triple certificates, and
the arithmetic used to force an 80-word shortening. The published
classification and the identification of coordinate shortenings with the
12-point extension problem are invoked in the argument above.

The exact number of extension blocks for either representative is 38.
For the upper bound, partition the 95 eligible four-sets into 40 or 39
groups of pairwise conflicting options. A 39-word extension would have
to meet all but at most one group, so forbidding two simultaneous misses
in the first case and any miss in the second gives small CNF instances.
Lean's LRAT checker accepted the two refutations. Explicit 38-word
extensions provide the matching lower bounds.

~~~sh
lake build A13Packing.SteinerDesign
lake env lean A13Packing/ConstantWeight13.lean
work=.lake/a13/replay-shortening
mkdir -p "$work"
python3 -B python/a13_optimal_shortening.py "$work"
for label in brouwer80 switched80; do
  lake env lean --run A13Packing/SteinerLRAT.lean "$work/$label-extend39.cnf" \
    "python/a13_witnesses/$label-extend39.lrat"
done
~~~

## Reduction for the 128-word case

A 128-word code has no 80-word zero-shortening by the same extension bound.
Every point therefore belongs to at least 49 blocks. A pair belongs to
at most 17 blocks since its triple link packs triangles in \(K_{11}\).
Eighteen triangles would leave a single edge, although every leave
degree is even. Summing the pair degrees through a point also gives a
point-degree upper bound of 51.

The sum of point degrees is 640, which exceeds \(13\cdot49\) by three.
Thus at least ten points have degree 49. For any such point, the sum of
the deficits \(17-d_{ij}\) over the other 12 points is eight. If \(m\)
is the number of degree-49 points, the deficits within their pairs sum
to at most \(4m\), which is less than \(\binom m2\). Some pair of
degree-49 points therefore has pair degree 17.

Use that pair as the two distinguished points. Its link is one of the two
maximum 17-block triple packings on 11 points, up to permutation.
The four layers with neither point, just the first, just the second, and
both points must contain 47, 32, 32, and 17 blocks, respectively. This
reduces the case of 128 to two anchored completion searches.
[Classification of the 17-block links, Table 2](https://www.sciencedirect.com/science/article/pii/S0012365X11002238/pdf#page=5).

## Reduction for the 127-word case

The same shortening bound gives minimum point degree 48 at size 127.
At most one point can have degree at least 50. The pairs $(50,50)$ and
$(50,51)$ are excluded by the high-degree link search, and a pair of
degree-51 points allows at most 119 blocks by the octahedral-link search.
See the [double degree-51 search](STEINER13_OCTAHEDRAL.md#two-degree-51-points).
The total degree sum is 635. The remaining profiles are eleven degree-49
points and two degree-48 points, nine degree-49 and three degree-48 points
with a degree-50 point, or eight degree-49 and four degree-48 points with
a degree-51 point. [Lean arithmetic](A13Packing/A13Structure.lean).

In the first profile some pair of degree-49 points has pair degree 17.
There are 55 pairs among the eleven degree-49 points and their deficits
sum to at most 44. In the second profile a degree-50 point has only four
incident deficits and therefore has pair degree 17 with some degree-49
point. In the last profile all pairs through the degree-51 point have
degree 17. The resulting core sizes for these two-root searches are 46,
45, and 44, respectively.

In the degree-51 profile, every degree-49 point link is maximal under
adding a four-set. If a four-set is addable at such a point, its new
five-set conflicts with at most one existing block because its four faces
through that point are unused. With no conflict this would give 128
blocks. Otherwise replacing the blocker raises the degree to 50. The
original degree-51 point drops by at most one, giving two points of
degree at least 50 in a packing of size 127, which the high-degree
searches exclude.
