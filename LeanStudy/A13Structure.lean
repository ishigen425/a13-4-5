import Std

namespace A13Structure

/-- With six moving coordinates, count the four-faces through two or four
moving coordinates. The forbidden one- and five-point classes have size zero. -/
theorem six_moving_coordinates_bound (old two three four : Nat)
    (old_bound : old ≤ 3)
    (two_faces : 3 * two + 3 * three ≤ 315)
    (four_faces : four ≤ 15) :
    old + two + three + four ≤ 123 := by
  omega

/-- In a degree-four component of a triangular leave, the edge and face
counts and the bound on its Euler characteristic force six vertices. -/
theorem degree_four_component_size (vertices edges faces : Nat)
    (neighbor_count : 5 ≤ vertices)
    (edge_count : edges = 2 * vertices)
    (face_count : 3 * faces = 4 * vertices)
    (cycle_space : vertices + faces ≤ edges + 2) :
    vertices = 6 := by
  omega

/-- The two six-sets of an octahedral leave have equal internal block counts. -/
theorem octahedral_link_margins (a b c d e : Nat)
    (first : 4 * a + b = 12)
    (second : 3 * b + 2 * c = 90)
    (third : 2 * c + 3 * d = 90)
    (fourth : d + 4 * e = 12) :
    a = e ∧ b = d ∧ b = 12 - 4 * a ∧ c = 27 + 6 * a ∧ a ≤ 3 := by
  omega

/-- The classified shortenings give minimum degree 49 at size 128.
    These are the only point-degree profiles between 49 and 51. -/
theorem profiles_at_128 (d49 d50 d51 : Nat)
    (points : d49 + d50 + d51 = 13)
    (incidences : 49 * d49 + 50 * d50 + 51 * d51 = 5 * 128) :
    (d49 = 10 ∧ d50 = 3 ∧ d51 = 0) ∨ (d49 = 11 ∧ d50 = 1 ∧ d51 = 1) := by
  omega

/-- At size 127 the minimum degree is 48. Excluding two points of degree
    at least 50 reduces the search to three profiles. -/
theorem profiles_at_127 (d48 d49 d50 d51 : Nat)
    (points : d48 + d49 + d50 + d51 = 13)
    (incidences : 48 * d48 + 49 * d49 + 50 * d50 + 51 * d51 = 5 * 127)
    (high : d50 + d51 ≤ 1) :
    (d48 = 2 ∧ d49 = 11 ∧ d50 = 0 ∧ d51 = 0) ∨
    (d48 = 3 ∧ d49 = 9 ∧ d50 = 1 ∧ d51 = 0) ∨
    (d48 = 4 ∧ d49 = 8 ∧ d50 = 0 ∧ d51 = 1) := by
  omega

/-- A 126-word packing of maximum point degree 49 contains at least six
    degree-49 points once the minimum degree is 47. -/
theorem six_degree49_at_126 (d47 d48 d49 : Nat)
    (points : d47 + d48 + d49 = 13)
    (incidences : 47 * d47 + 48 * d48 + 49 * d49 = 5 * 126) : 6 ≤ d49 := by
  omega

/-- With at most one degree-49 point and maximum point degree 49, the
    degree sum at size 125 fixes every point degree. -/
theorem regular_case_at_125 (d46 d47 d48 d49 : Nat)
    (points : d46 + d47 + d48 + d49 = 13)
    (incidences : 46 * d46 + 47 * d47 + 48 * d48 + 49 * d49 = 5 * 125)
    (cap : d49 ≤ 1) : d46 = 0 ∧ d47 = 0 ∧ d48 = 12 ∧ d49 = 1 := by
  omega

/-- Five old points with degree at most 31 in the off-root packing
are incompatible with 76 blocks when the other degrees are at most 32. -/
theorem at_most_four_small_degrees_at_size127 (low high lowSum highSum : Nat)
    (points : low + high = 12)
    (low_bound : lowSum ≤ 31 * low)
    (high_bound : highSum ≤ 32 * high)
    (degree_sum : lowSum + highSum = 380) : low ≤ 4 := by
  omega

/-- At size 126, at least three of the old points have off-root degree 32. -/
theorem degree32_points_at_size126 (low high lowSum highSum : Nat)
    (points : low + high = 12)
    (low_bound : lowSum ≤ 31 * low)
    (high_bound : highSum ≤ 32 * high)
    (degree_sum : lowSum + highSum = 5 * (126 - 51)) : 3 ≤ high := by
  omega

/-- At size 124 or 125, use old points of off-root degree 31 or 32. -/
theorem degree31_or32_at_size124_or125 (size low high lowSum highSum : Nat)
    (size_bound : size = 124 ∨ size = 125)
    (points : low + high = 12)
    (low_bound : lowSum ≤ 30 * low)
    (high_bound : highSum ≤ 32 * high)
    (degree_sum : lowSum + highSum = 5 * (size - 51)) :
    3 ≤ high ∧ (size = 125 → 5 ≤ high) := by
  rcases size_bound with h | h <;> omega

/-- Without higher-degree points at size 126, six points can be chosen
with degree 49. -/
theorem degree49_points_at_size126 (d47 d48 d49 : Nat)
    (points : d47 + d48 + d49 = 13)
    (degree_sum : 47 * d47 + 48 * d48 + 49 * d49 = 5 * 126) :
    6 ≤ d49 := by
  omega

/-- Among six degree-49 points, fifteen deficits of at least two would
exceed the incidence budget of eight at each point. -/
theorem six_degree49_pair_budget (deficit_sum : Nat)
    (row_bound : 2 * deficit_sum ≤ 6 * 8) : deficit_sum < 15 * 2 := by
  omega

/-- At size 125, the degree sum still forces a degree-49 point and
at least six other points of degree at least 48. -/
theorem high_degree_points_at_size125 (d46 d47 d48 d49 : Nat)
    (points : d46 + d47 + d48 + d49 = 13)
    (degree_sum : 46 * d46 + 47 * d47 + 48 * d48 + 49 * d49 = 5 * 125) :
    1 ≤ d49 ∧ 7 ≤ d48 + d49 ∧ 14 ≤ d48 + 2 * d49 := by
  omega

/-- A size-124 packing with a degree-50 point leaves 74 off-root blocks.
If every old point has off-root degree at most 31, at most two old
points have off-root degree below 31. -/
theorem at_most_two_unsaturated_old_points_at_size124
    (low saturated lowSum saturatedSum : Nat)
    (points : low + saturated = 12)
    (low_bound : lowSum ≤ 30 * low)
    (saturated_bound : saturatedSum ≤ 31 * saturated)
    (degree_sum : lowSum + saturatedSum = 5 * (124 - 50)) : low ≤ 2 := by
  omega

/-- An uncovered graph on ten vertices, each of odd degree, leaves
at most thirteen triangles in a triangle packing. -/
theorem triangle_packing_on_ten (triangles uncoveredEdges : Nat)
    (incidences : 10 ≤ 2 * uncoveredEdges)
    (partition : 3 * triangles + uncoveredEdges = 45) : triangles ≤ 13 := by
  omega

/-- In the link of a degree-48 point, at most 35 blocks avoid a second
point, so their common degree is at least 13. -/
theorem common_degree_of_degree48 (common avoiding : Nat)
    (quartet_cap : avoiding ≤ 35) (partition : common + avoiding = 48) :
    13 ≤ common := by
  omega

/-- If every point of a 124-block packing has degree between 45 and 48,
then at least nine points have degree 48. -/
theorem nine_degree48_at_size124 (d45 d46 d47 d48 : Nat)
    (points : d45 + d46 + d47 + d48 = 13)
    (incidences : 45 * d45 + 46 * d46 + 47 * d47 + 48 * d48 = 5 * 124) :
    9 ≤ d48 := by
  omega

/-- With at most one regular degree-48 point and one with exactly one
pair of degree 17, each remaining degree-48 point has a pair of degree
at least 16 with another remaining point. If there are exactly seven
remaining points, the regular point contributes a deficit of one. -/
theorem degree48_pair_budget (regular onePair remaining inside outside : Nat)
    (high : 9 ≤ regular + onePair + remaining)
    (regularCap : regular ≤ 1) (onePairCap : onePair ≤ 1)
    (regularDeficit : regular ≤ outside) (row : inside + outside = 12) :
    inside < 2 * (remaining - 1) := by
  omega

/-- At an ordinary point sharing 17 blocks with the first root, the
projection of its first-root-only blocks uses every available pair
except two when four fixed triples contain the point, or four when
five of them do. -/
theorem second_degree17_projection (fixed triangles leftover : Nat)
    (fixedCount : fixed = 4 ∨ fixed = 5) (triangleCount : fixed + triangles = 17)
    (pairs : fixed + 3 * triangles + leftover = 45) :
    (fixed = 4 ∧ triangles = 13 ∧ leftover = 2) ∨
    (fixed = 5 ∧ triangles = 12 ∧ leftover = 4) := by
  omega

end A13Structure
