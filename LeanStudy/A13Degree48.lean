import Std

namespace A13Degree48

private theorem sum_bound (degrees : List Nat) (cap : Nat)
    (bounds : ∀ degree ∈ degrees, degree ≤ cap) :
    degrees.sum ≤ cap * degrees.length := by
  induction degrees with
  | nil => simp
  | cons first rest ih =>
    have head := bounds first List.mem_cons_self
    have tail := ih (fun degree listed => bounds degree (List.mem_cons_of_mem first listed))
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- In a quadruple packing on eleven points, the ten incident pair degrees
at a point are at most four each. This bounds the total at 35 quadruples. -/
theorem eleven_point_quadruples_bound (blocks : Nat) (degrees : List Nat)
    (vertices : degrees.length = 11)
    (local_bound : ∀ degree ∈ degrees, 3 * degree ≤ 40)
    (incidences : degrees.sum = 4 * blocks) : blocks ≤ 35 := by
  have cap : ∀ degree ∈ degrees, degree ≤ 13 := by
    intro degree listed
    have bound := local_bound degree listed
    omega
  have total := sum_bound degrees 13 cap
  omega

/-- With one pair of degree 17, the other eleven pair deficits in a
degree-48 row consist of one two and ten ones. -/
theorem single_zero_deficit_profile (c1 c2 c3 c4 : Nat)
    (vertices : 1 + c1 + c2 + c3 + c4 = 12)
    (total : c1 + 2 * c2 + 3 * c3 + 4 * c4 = 12) :
    c1 = 10 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 0 := by
  omega

/-- The 12 old degrees at size 124 with a unique degree-49 point sum to
571. At least seven old points have degree 48. -/
theorem seven_old_points_of_degree48 (c45 c46 c47 c48 : Nat)
    (vertices : c45 + c46 + c47 + c48 = 12)
    (incidences : 45 * c45 + 46 * c46 + 47 * c47 + 48 * c48 = 571) :
    7 ≤ c48 := by
  omega

/-- A row of total deficit eight has at most four positions of deficit
at least two. Thus among seven old degree-48 points some are paired
at degree at least 16 with the degree-49 point. -/
theorem common_pair_degree_at_least_sixteen (weak strong : Nat)
    (old_high : 7 ≤ weak + strong)
    (deficit_budget : 2 * weak ≤ 8) : 3 ≤ strong := by
  omega

end A13Degree48
