# Point links and symmetry in \(A(13,4,5)\)

View a codeword as a five-subset of thirteen points. Distance at least
four means that no four-set belongs to two codewords.

## The leave of a point of degree 51

Fix a pair of points \(p,q\). The blocks through the pair give a
collection of triples on eleven other points with no repeated pair.
At most eighteen triples fit by counting pairs. Eighteen would leave
a single edge, whereas all degrees of the leave are even. Thus the
pair degree is at most seventeen. At equality four edges remain.
The only simple even graph with four edges is a four-cycle.

Suppose \(p\) lies in 51 blocks. Summing the twelve pair degrees
through \(p\) gives \(4\cdot51=12\cdot17\), so all of them are
seventeen. The uncovered triples in its quadruple link form a
three-uniform leave on the twelve points other than \(p\). The link of
every vertex in this leave is the four-cycle just identified. Its
skeleton therefore has degree four, with each edge in two triangles
and each vertex in four triangles.

In a connected component of the skeleton, write \(v,e,f\) for its
numbers of vertices, edges and triangles. Then \(e=2v\) and \(3f=4v\).
The graph of triangles adjacent across an edge is connected. Around
each vertex this holds because its link is a cycle, and a path in
the skeleton joins any two such vertex neighborhoods. In the binary
edge space, the boundaries of the triangles thus have rank \(f-1\).
Indeed a sum of triangle boundaries is zero exactly when both
triangles on each edge have the same coefficient. These boundaries
lie in the cycle space, of dimension \(e-v+1\). Therefore
\(v-e+f\le2\), so \(v\le6\). A simple graph of degree four has
at least five vertices, and \(3\mid v\), so \(v=6\).

On six vertices the skeleton is the complete graph minus a perfect
matching. Its eight triangles are exactly the choices of one point
from each of the three matched pairs. Thus the entire leave is two
disjoint octahedron boundaries.

If the two six-point sets are \(A,B\), write \(l_i\) for the number
of link quads having \(i\) points in \(A\). Counting the link triples
by their intersections with \(A\) yields
\[
4l_0+l_1=12,\quad 3l_1+2l_2=90,\quad
2l_2+3l_3=90,\quad l_3+4l_4=12.
\]
Thus \(l_0=l_4=k\), \(l_1=l_3=12-4k\), and \(l_2=27+6k\).
The internal quads in each six-set can only be unions of two of its
three opposite pairs. For fixed \(k\in\{0,1,2,3\}\), permutations of
the three opposite pairs can normalize their selected internal
quads. These are four exact cases for testing an extension with a
degree-51 point. [Lean arithmetic](A13Packing/A13Structure.lean)

## Classifying all degree-51 links

Each triple contained in a six-set that is neither octahedral nor
covered by an internal quad lies inside exactly one unchosen union
of opposite pairs. Give it the color of its opposite-side vertex
in the link quad covering it. Triples of the same color may share
at most one old point. At an edge \(aa'\) in \(A\), the cross
quads of type two-plus-two induce a matching on the points of \(B\)
other than the colors of the missing triples through \(aa'\).

At a vertex \(a\) in \(A\), these matchings partition the edges of
\(B\) outside the triples colored \(a\). If \(\gamma_a\) is the
number of missing triples in \(A\) containing \(a\), the matchings
have \(15-\gamma_a\) edges there. Thus \(\gamma_a/3\) opposite
triples have color \(a\). At an ordered cross pair \(a,b\),
the number of incidences in the matchings is \(5-2X_{ab}\),
where \(X_{ab}\) counts missing triangles through \(a\) colored \(b\).
Counting on the other side gives \(X_{ab}=Y_{ab}\), where \(Y_{ab}\)
counts triangles through \(b\) colored \(a\).

For \(k<3\), the search lists the colored triangles of \(A\) up to
relabeling on each side. It lists the color classes on \(B\) matching
the rows of the matrix \(X\), then assigns the cross matchings
subject to their disjointness at each vertex of \(A\).

For \(k=3\), every \(A\)-edge receives a perfect matching of \(B\).
The five matchings around an \(A\)-vertex form a one-factorization
of \(K_6(B)\). The six possible factorizations are checked by listing
the perfect matchings and disjoint five-subsets. Two distinct
factorizations have exactly one matching in common. If some
vertices use distinct factorizations then no factorization can occur
twice, because an outside vertex would use the same matching on two
incident edges. Hence either all six factorizations are distinct, in
which case they force every edge matching, or all coincide, in which
case the edge colors give a one-factorization of \(A\).

The [enumerator](python/a13_octahedron_extension.py) checks the
uncovered triples of every link and identifies relabelings preserving
the octahedra, including their interchange. It gives respectively
3, 1, 4 and 9 isomorphism classes at \(k=0,1,2,3\).
The four independent catalogue-complement formulas forbid all
768, 32, 288 and 5,040 images in the normalized coordinates.
Lean accepted their refutations in 95,580 proof actions.
[Certificate audit](python/a13_octahedral_audit.txt)

## Two degree-51 points

Two degree-51 roots share 17 blocks, represented by a common
triple system on the other eleven points. At each rooted link
representative, distinguish each possible second root and record
the other 34 quads on those eleven points. The
[join generator](python/a13_double_max_points.py) aligns the common
triple systems by their isomorphisms. It checks 1,828 aligned
pairs of the two arms, from 35 arms and two common triple-system
isomorphism classes. Only two pairs have disjoint arms. These
give two 85-block instances whose remaining blocks avoid both roots.

For each instance, 35 further blocks would give a code of size 120.
The two exact packing refutations exclude this. The explicit
[119-word code](python/steiner21_witnesses/a13-double-degree51-packing-119.txt)
attains the conditional optimum and has degree 51 at both roots.
[Certificate audit](python/a13_double_max_points_audit.txt)

## Seven degree-51 links excluded at size 127

Consider a code of size 127 with a degree-51 root and all other
degrees at most 49. Each old point already belongs to 17 root
blocks, so its off-root degree is at most 32. There are 76 off-root
blocks, giving degree sum 380. Thus a link for which five old
points have off-root degree at most 31 cannot occur.
[Lean arithmetic](A13Packing/A13Structure.lean)

At an old point, 160 candidate off-root blocks avoid the fixed link.
The exact subproblem asks for 32 of them with disjoint four-faces.
Lean accepted ten certificates excluding this at chosen vertices.
Relabeling each vertex by the automorphisms of its link certifies
the following numbers of old points with off-root degree at most
31, in zero-based link order.

| \(k=3\) link | 0 | 2 | 3 | 4 | 5 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Old points with degree at most 31 | 6 | 8 | 12 | 8 | 8 | 6 | 8 |

The proof action count is 5,932,482. The audit records each vertex
orbit as a bit mask on the twelve old points, checked by the
generator's point-orbit function.
[Certificate audit](python/a13_degree51_caps_audit.txt)

~~~sh
mkdir -p .lake/a13-caps-replay
work=.lake/a13-caps-replay
CADICAL="$(lean --print-prefix)/bin/cadical"
while read -r internal case vertex orbit seed variables clauses actions dimacs proof; do
  file="$work/cap-$internal-$case-$vertex"
  python3 -B python/a13_octahedron_extension.py "$file.cnf" \
    --internal "$internal" --case "$case" --vertex "$vertex" --count 32 || exit 1
  test "$(sha256sum "$file.cnf" | cut -d' ' -f1)" = "$dimacs" || exit 1
  status=0
  "$CADICAL" -q --lrat --seed="$seed" "$file.cnf" "$file.lrat" || status=$?
  test "$status" -eq 20 || exit 1
  test "$(sha256sum "$file.lrat" | cut -d' ' -f1)" = "$proof" || exit 1
  replay=$(lake env lean --run A13Packing/SteinerLRAT.lean "$file.cnf" "$file.lrat") || exit 1
  printf '%s\n' "$replay" | rg -xF "Read $actions proof actions" || exit 1
  rm -f "$file.cnf" "$file.lrat"
done < python/a13_degree51_caps_audit.txt
~~~

## Excluding a degree-51 point at size 124 and above

The shorter codes obtained by deleting a coordinate from words that
avoid it have at most 79 words in a code of size at least 124, by the
[80-word extension exclusions](CONSTANT_WEIGHT_13.md). The
[high-degree exclusions](CONSTANT_WEIGHT_13_HIGH_LINKS.md) and the
two-degree-51 search give degree at most 49 at every point other
than the degree-51 point. For a code of size \(n\), the off-root
degrees are therefore between \(n-96\) and 32. Each of the twelve
old points has degree 17 within the fixed root blocks.

The \(k=0\) representative 1 has no extension at size 127. Its CNF
requires 76 off-root pentads, degrees 31–32 with eight degrees 32,
and off-root pair degree at most \(17-\rho_{ij}\), where
\(\rho_{ij}\) counts the fixed root blocks containing the old pair
\(ij\). Lean accepted its 3,406,692 LRAT actions.
[Certificate audit](python/a13_degree51_size127_audit.txt)

For the remaining nine links at size 127, use 32 off-root pentads
through a distinguished old point \(q\) and 44 avoiding \(q\).
Eight old points have off-root degree 32, so any union of old-point
orbits covering at least five labels contains such a point. At
size 126 the off-root incidence sum is 375, so at least three old
points have degree 32. A union covering ten labels suffices.
Use 32 pentads through \(q\) and 43 avoiding it in this case.
At sizes 124 and 125, the off-root incidence sums are 365 and 370.
Twelve degrees at most 30 sum to at most 360, and each old point of
degree above 30 adds at most two to that bound. At least three old
points have degree 31 or 32 at size 124, and at least five at size 125.
Orbit unions covering ten and eight labels respectively must hit these
points. Branch on both degrees at the chosen label, with \(n-51-d_q\)
pentads avoiding it.
[Arithmetic checks in Lean](A13Packing/A13Structure.lean)

All 384 off-root candidates avoid the 51 rooted quadruples. Two
rooted quadruples cannot be contained in the same pentad, so the
count is \(\binom{12}{5}-51\cdot8\). Of these, 160 contain \(q\),
because 17 rooted quadruples through \(q\) disallow eight pentads
each and the other 34 disallow one each. The remaining 224 avoid
\(q\). Two candidates are compatible exactly when they share at
most three points.

The [input generator](python/a13_degree51_join.py) records the
selected old-point orbits and all off-root candidates. The
[exhaustive search](python/a13_degree51_join.cpp) first finds a
clique of the required size among pentads containing \(q\). It
then searches among the compatible pentads avoiding \(q\) for
the remaining blocks. Each recursion takes a possible last vertex in a fixed
order for that recursion, keeping only its neighbors and earlier
vertices. The order groups vertices by a greedy proper coloring.
A prefix colored with fewer colors than the target clique size
cannot contain a solution. The tail pool only decreases while
choosing the arm, so a coloring of that intermediate pool gives an
upper bound for every subsequent tail. Pair and point upper bounds
can exclude a block as soon as it would exceed one of those bounds.
During tail search a point can also have too few remaining
candidates to reach its minimum degree.

| Size | Link representatives in the join | Point branches | Arm nodes | Arms sent to tail search | Tail nodes |
| --- | ---: | ---: | ---: | ---: | ---: |
| 127 | 9 | 10 | 210,369,858 | 3,212 | 47,096 |
| 126 | 17 | 33 | 625,433,935 | 7,784 | 187,555 |
| 125 | 17 | 44 | 1,793,097,711 | 183,078 | 11,071,685 |
| 124 | 17 | 66 | 2,607,183,039 | 201,527 | 30,538,347 |

Every branch exhausted its search. The results for size 124 suffice
for the general bound. A larger code with a degree-51 point would
have a 124-word subcode retaining all 51 words through that point.
The join exclusions use native exhaustive enumeration. The point-count
arithmetic and the separate CNF certificates above have Lean checks.
[Join audit](python/a13_degree51_join_audit.txt)

~~~sh
work=.lake/a13-51-join
mkdir -p "$work"
g++ -O3 -std=c++17 python/a13_degree51_join.cpp -o "$work/join"
for size in 124 125 126 127; do
  python3 -B python/a13_degree51_join.py "$work/$size" --size "$size" > "$work/plan-$size"
  awk -v size="$size" '{
    print size, $1, $2, $3, 32, $4
    if (size <= 125) print size, $1, $2, $3, 31, $4
  }' "$work/plan-$size"
done | sort > "$work/plan"
awk '$1 !~ /^#/ {print $1, $2, $3, $4, $5, $6}' python/a13_degree51_join_audit.txt |
  sort > "$work/audit-plan"
cmp "$work/plan" "$work/audit-plan" || exit 1
while read -r size internal case point arm orbit digest arms checked tails; do
  file="$work/$size/k$internal-case$case.in"
  test "$(sha256sum "$file" | cut -d' ' -f1)" = "$digest" || exit 1
  test "$("$work/join" "$point" "$size" 18446744073709551615 "$arm" < "$file")" = \
    "root $point UNSAT arms $arms cores $checked tail $tails" || exit 1
done < <(rg -v '^#' python/a13_degree51_join_audit.txt)
~~~

To reproduce the separate \(k=0\) certificate, the solver seed is 54.
Its binary LRAT file takes about 263 MiB.

~~~sh
work=.lake/a13-51-cert
mkdir -p "$work"
python3 -B python/a13_octahedron_extension.py "$work/link.cnf" \
  --internal 0 --case 1 --size127
CADICAL="$(lean --print-prefix)/bin/cadical"
status=0
"$CADICAL" -q --lrat --seed=54 "$work/link.cnf" "$work/link.lrat" || status=$?
test "$status" -eq 20 || exit 1
lake env lean --run A13Packing/SteinerLRAT.lean "$work/link.cnf" "$work/link.lrat"
~~~

## Changes through one point of the 123-word code

Keep every block of the published code avoiding a specified point
and vary all blocks containing it. The [encoder](python/a13_one_root_extension.py)
reproduces the published [block list](https://aeb.win.tue.nl/codes/cwc/d4/a13.4.5.123H).
Lean accepted all 13 exclusions at size 124 in 72,684 LRAT actions.
[Certificate audit](python/a13_octahedral_audit.txt)

~~~sh
mkdir -p .lake/a13-root-replay
work=.lake/a13-root-replay
CADICAL="$(lean --print-prefix)/bin/cadical"
while read -r record seed variables clauses actions dimacs proof; do
  file="$work/$record"
  case=$(printf '%s\n' "$record" | awk -F- '{print $NF}')
  if [[ "$record" == link-catalogue-* ]]; then
    python3 -B python/a13_octahedron_extension.py "$file.cnf" \
      --internal "$case" --verify-catalogue || exit 1
  else
    python3 -B python/a13_one_root_extension.py "$case" "$file.cnf" || exit 1
  fi
  test "$(sha256sum "$file.cnf" | cut -d' ' -f1)" = "$dimacs" || exit 1
  status=0
  "$CADICAL" -q --lrat --seed="$seed" "$file.cnf" "$file.lrat" || status=$?
  test "$status" -eq 20 || exit 1
  test "$(sha256sum "$file.lrat" | cut -d' ' -f1)" = "$proof" || exit 1
  replay=$(lake env lean --run A13Packing/SteinerLRAT.lean "$file.cnf" "$file.lrat") || exit 1
  printf '%s\n' "$replay" | rg -xF "Read $actions proof actions" || exit 1
  rm -f "$file.cnf" "$file.lrat"
done < python/a13_octahedral_audit.txt
~~~

## Symmetry restrictions at 124 words

If a packing is invariant under a permutation with cycle type
\(2^3 1^7\) or \(3^2 1^7\), a block with one or five moving points
would repeat a four-face under the permutation. In the first
type it uses only one partial transposition pair. In the second
it uses only one partial three-cycle, and a nonempty proper subset
of a three-cycle moves one of its points under rotation. Write
\(b_i\) for the number with \(i\) moving points. A block of type two
or three consumes three of the 315 four-faces with two moving
points, so \(b_2+b_3\le105\). Each block with four moving points
consumes a different four-set on the six moving points, so
\(b_4\le15\). Also \(b_0\le3\), since the complements of the
fixed-point five-sets are disjoint pairs. The total is at most 123.

An involution moving two points disallows a block containing just
one of them. The two layers are bounded by 66 on the remaining
eleven points and 17 through the moved pair. An involution moving
four points allows only zero, two, or four moving points per block.
There are at most 18 blocks on the nine fixed points, at most 12
blocks through each of the six specific moving pairs that use only
that pair, and at most one block through all four moved points.
Consequently any involution of a code of size at least 124 must move
at least eight points.

The [orbit encoder](python/a13_orbit_packing.py) discards any orbit
repeating an actual four-face. Each remaining orbit can be selected
once, with its size contributing to the code size. Four-face orbits
require at most one covering orbit. Lean checked certificates
excluding size at least 124 for cycle types \(3^2 1^7\),
\(5^2 1^3\) and \(6^2 1\).
[Certificate audit](python/a13_orbit_packing_audit.txt)

~~~sh
mkdir -p .lake/a13-replay
work=.lake/a13-replay
CADICAL="$(lean --print-prefix)/bin/cadical"
while read -r case seed variables clauses actions dimacs proof; do
  file="$work/orbit-$case"
  python3 -B python/a13_orbit_packing.py "$case" "$file.cnf" || exit 1
  test "$(sha256sum "$file.cnf" | cut -d' ' -f1)" = "$dimacs" || exit 1
  status=0
  "$CADICAL" -q --lrat --seed="$seed" "$file.cnf" "$file.lrat" || status=$?
  test "$status" -eq 20 || exit 1
  test "$(sha256sum "$file.lrat" | cut -d' ' -f1)" = "$proof" || exit 1
  replay=$(lake env lean --run A13Packing/SteinerLRAT.lean "$file.cnf" "$file.lrat") || exit 1
  printf '%s\n' "$replay" | rg -xF "Read $actions proof actions" || exit 1
  rm -f "$file.cnf" "$file.lrat"
done < python/a13_orbit_packing_audit.txt
~~~
