import Std

namespace A13Unique49

/-- If a 124-block packing has a single point of degree 49 and no point
of higher degree, the degrees of its old points have total deficit five. -/
theorem oldDeficit (d45 d46 d47 d48 : Nat)
    (count : d45 + d46 + d47 + d48 = 12)
    (incidences : 45 * d45 + 46 * d46 + 47 * d47 + 48 * d48 + 49 = 5 * 124) :
    3 * d45 + 2 * d46 + d47 = 5 ∧ 7 ≤ d48 := by
  omega

private theorem sum_le_of_sublist {small large : List Nat} (h : small.Sublist large) :
    small.sum ≤ large.sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

private theorem length_le_sum {xs : List Nat} (positive : 0 ∉ xs) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≠ 0 := fun eq => positive (by simp [eq])
    have hxs : 0 ∉ xs := fun hm => positive (List.mem_cons_of_mem _ hm)
    have smaller := ih hxs
    simp only [List.sum_cons, List.length_cons]
    omega

/-- Any six selected old points include one of degree 48. The values in
the lists are deficits from degree 48. -/
theorem sixPointsIncludeDegree48 {selected all : List Nat}
    (inside : selected.Sublist all) (six : 6 ≤ selected.length) (budget : all.sum = 5) :
    0 ∈ selected := by
  by_cases present : 0 ∈ selected
  · exact present
  · exfalso
    have selected_le := sum_le_of_sublist inside
    have count_le := length_le_sum present
    omega

private theorem sum_le_of_bound (xs : List Nat) (bound : ∀ x ∈ xs, x ≤ 13) :
    xs.sum ≤ 13 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := bound x (by simp)
    have tail := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons]
    omega

/-- In a triple packing by four-sets on eleven points, every pair lies
in at most four blocks. Each point's pair incidences bound its degree by
13, and the total incidence count bounds the number of blocks by 35. -/
theorem quadPackingBound (degrees : List Nat) (blocks : Nat)
    (points : degrees.length = 11) (pairIncidences : ∀ d ∈ degrees, 3 * d ≤ 10 * 4)
    (total : degrees.sum = 4 * blocks) : blocks ≤ 35 := by
  have sum_bound := sum_le_of_bound degrees (fun d hd => by
    have row := pairIncidences d hd
    omega)
  omega

/-- A degree-48 point shares at least thirteen blocks with any other
point, since the part of its link avoiding that point has size at most 35. -/
theorem pairLowerBound (through avoiding : Nat)
    (degrees : List Nat) (total : through + avoiding = 48) (points : degrees.length = 11)
    (pairIncidences : ∀ d ∈ degrees, 3 * d ≤ 40) (incidences : degrees.sum = 4 * avoiding) :
    13 ≤ through := by
  have bound := quadPackingBound degrees avoiding points pairIncidences incidences
  omega

end A13Unique49
