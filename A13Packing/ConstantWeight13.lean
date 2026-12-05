import A13Packing.SteinerDesign

/-!
# Constant-weight codes of length 13 and weight 5

Identify a binary word with the set of coordinates equal to one. Two
distinct five-sets have Hamming distance at least four exactly when
they share no four-set. Thus a binary (13,4,5) code is a 4-packing of
five-sets, as in the question of determining A(13,4,5).
-/

namespace ConstantWeight13

/-- There is a binary (13,4,5) code of size at least `size`. -/
def HasCodeAtLeast (size : Nat) : Prop :=
  ∃ blocks : List (List (Fin 13)),
    SteinerDesign.IsSteinerPacking 4 5 13 blocks ∧ size ≤ blocks.length

-- The published 123-word code in Brouwer's table, read as base-16 masks:
-- https://aeb.win.tue.nl/codes/cwc/d4/a13.4.5.123H
private def publishedMasks : List Nat :=
  [4371, 55, 171, 369, 913, 1201, 1301, 1315, 3091, 1417,
   4513, 6179, 4657, 2105, 2849, 1573, 5161, 3085, 6665, 1561,
   1099, 1857, 3713, 2435, 779, 327, 301, 4111, 4249, 4425,
   4869, 7425, 5201, 6165, 3169, 2213, 4197, 737, 6337, 211,
   205, 597, 647, 5253, 5635, 4404, 4490, 4808, 5472, 7696,
   5148, 5896, 1256, 5520, 5792, 5700, 6220, 4756, 7040, 4634,
   5170, 1356, 6290, 4898, 6662, 6466, 4652, 4262, 4336, 314,
   406, 472, 482, 590, 632, 690, 796, 868, 936, 1178,
   4202, 3142, 1070, 1444, 1558, 1676, 1744, 1840, 1922, 2078,
   2162, 2250, 2342, 2388, 2444, 2480, 2602, 2612, 2712, 2756,
   2888, 7178, 3160, 1140, 3220, 3234, 1362, 3368, 3520, 3844,
   1634, 4944, 188, 4182, 7204, 5382, 4548, 6752, 6312, 6424,
   2834, 5314, 2627]

private def publishedCode : List (List (Fin 13)) :=
  publishedMasks.map fun mask =>
    (List.finRange 13).filter fun point => mask.testBit point.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The published 123-word witness is a valid code, checked by Lean. -/
theorem publishedLowerBound : HasCodeAtLeast 123 := by
  refine ⟨publishedCode, (SteinerDesign.checkPacking_eq_true_iff 4 5 13 _).mp ?_, ?_⟩
  · decide +kernel
  · decide +kernel

private theorem length_le_cover {α β : Type} (items : List α) (labels : List β)
    (hits : β → α → Bool)
    (bounded : ∀ label ∈ labels, (items.filter (hits label)).length ≤ 1)
    (covers : ∀ item ∈ items, ∃ label ∈ labels, hits label item = true) :
    items.length ≤ labels.length := by
  induction labels generalizing items with
  | nil =>
    have empty : items = [] := List.eq_nil_iff_forall_not_mem.mpr fun item member => by
      obtain ⟨label, listed, _⟩ := covers item member
      cases listed
    simp [empty]
  | cons label labels ih =>
    let remainder := items.filter fun item => decide (¬hits label item = true)
    have split : items.length = (items.filter (hits label)).length + remainder.length := by
      simpa only [List.countP_eq_length_filter, remainder] using
        (List.length_eq_countP_add_countP (hits label) (l := items))
    have head_bound := bounded label List.mem_cons_self
    have tail_bound : remainder.length ≤ labels.length := by
      apply ih remainder
      · intro other member
        exact Nat.le_trans (((List.filter_sublist : remainder.Sublist items).filter _).length_le)
          (bounded other (List.mem_cons_of_mem _ member))
      · intro item member
        have ⟨old_member, misses⟩ := List.mem_filter.mp member
        obtain ⟨other, listed, hit⟩ := covers item old_member
        rcases List.mem_cons.mp listed with rfl | tail
        · simp [hit] at misses
        · exact ⟨other, tail, hit⟩
    simp only [List.length_cons]
    omega

/-- A family of new words through one extra coordinate, with that coordinate removed. -/
def IsExtension (core extension : List (List (Fin 12))) : Prop :=
  SteinerDesign.IsSteinerPacking 3 4 12 extension ∧
  ∀ block ∈ extension, ∀ old ∈ core, ¬block.Sublist old

private def checkTripleCover (core triples : List (List (Fin 12))) : Bool :=
  let points := List.finRange 12
  triples.all (fun t => decide (t.Sublist points ∧ t.length = 3)) &&
  (SteinerDesign.subsetsOfSize 4 points).all (fun b =>
    core.any (fun old => decide (b.Sublist old)) ||
    triples.any (fun t => decide (t.Sublist b)))

private theorem extension_le_of_check {core triples extension : List (List (Fin 12))}
    (check : checkTripleCover core triples = true)
    (valid : IsExtension core extension) : extension.length ≤ triples.length := by
  simp only [checkTripleCover, Bool.and_eq_true] at check
  apply length_le_cover extension triples (fun t b => decide (t.Sublist b))
  · intro t member
    have spec := of_decide_eq_true (List.all_eq_true.mp check.1 t member)
    exact valid.1.2 t spec.1 spec.2
  · intro b member
    have spec := SteinerDesign.mem_subsetsOfSize.mpr (valid.1.1.2 b member)
    have hit := List.all_eq_true.mp check.2 b spec
    simp only [Bool.or_eq_true] at hit
    rcases hit with old | covered
    · obtain ⟨old, listed, contained⟩ := List.any_eq_true.mp old
      exact False.elim (valid.2 b member old listed (of_decide_eq_true contained))
    · exact List.any_eq_true.mp covered

private def decode12 (masks : List Nat) : List (List (Fin 12)) :=
  masks.map fun mask => (List.finRange 12).filter fun point => mask.testBit point.val

/-- The listed 80-word code from Brouwer's constant-weight-code table. -/
def firstCore : List (List (Fin 12)) :=
  decode12 [87, 107, 155, 61, 182, 206, 241, 271, 405, 348, 370,
   440, 484, 551, 817, 602, 620, 2705, 681, 738, 790, 810,
   709, 899, 908, 976, 1054, 1075, 1101, 1126, 1144, 1194, 1219,
   1236, 1305, 1377, 3460, 1426, 1480, 1547, 1617, 1670, 1688, 1952,
   2094, 2137, 2204, 2258, 2280, 2698, 2573, 3209, 2149, 2183, 2497,
   3093, 3331, 2345, 2627, 1858, 3146, 2374, 3408, 2616, 2466, 3248,
   3848, 1588, 1797, 1324, 3617, 2912, 2644, 3776, 2724, 2356, 1189,
   841, 2330, 3602]

/-- The code obtained by switching the 42-word component in coordinates 10 and 11. -/
def secondCore : List (List (Fin 12)) :=
  decode12 [61, 87, 107, 155, 182, 206, 241, 271, 348, 370, 405,
   440, 484, 551, 602, 620, 681, 709, 738, 790, 810, 817,
   841, 899, 908, 976, 1070, 1075, 1113, 1125, 1159, 1180, 1234,
   1256, 1306, 1321, 1332, 1350, 1442, 1473, 1549, 1592, 1603, 1620,
   1674, 1681, 1700, 1888, 2078, 2125, 2150, 2168, 2213, 2218, 2243,
   2260, 2329, 2348, 2401, 2450, 2504, 2571, 2612, 2641, 2694, 2712,
   2821, 2882, 2976, 3093, 3146, 3209, 3248, 3331, 3408, 3460, 3602,
   3617, 3776, 3848]

private def firstTriples : List (List (Fin 12)) :=
  decode12 [2082, 2816, 3076, 19, 112, 137, 161, 261, 262, 266, 518,
   532, 584, 1064, 1120, 1153, 1296, 2312, 50, 140, 259, 273,
   324, 536, 656, 1058, 1540, 2116, 7, 11, 22, 49, 82,
   88, 97, 104, 194, 292, 400, 1048, 1089, 1154, 1312]

private def secondTriples : List (List (Fin 12)) :=
  decode12 [1792, 2082, 3076, 19, 112, 137, 161, 261, 262, 266, 518,
   532, 584, 1288, 2088, 2144, 2177, 2320, 50, 140, 259, 273,
   324, 536, 656, 1058, 1092, 2564, 7, 11, 22, 49, 82,
   88, 97, 104, 194, 292, 400, 1048, 1089, 1154, 1312]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem firstCore_valid :
    firstCore.length = 80 ∧ SteinerDesign.IsSteinerPacking 4 5 12 firstCore := by
  exact ⟨by decide +kernel, (SteinerDesign.checkPacking_eq_true_iff 4 5 12 _).mp (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem secondCore_valid :
    secondCore.length = 80 ∧ SteinerDesign.IsSteinerPacking 4 5 12 secondCore := by
  exact ⟨by decide +kernel, (SteinerDesign.checkPacking_eq_true_iff 4 5 12 _).mp (by decide +kernel)⟩

private def hasPairDegreeTen (core : List (List (Fin 12))) : Bool :=
  (SteinerDesign.subsetsOfSize 2 (List.finRange 12)).any fun pair =>
    (core.filter fun block => decide (pair.Sublist block)).length == 10

/-- Pair coverage counts distinguish the two representatives. -/
theorem core_degree_checks : hasPairDegreeTen firstCore = false ∧ hasPairDegreeTen secondCore = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem extension_of_firstCore {extension : List (List (Fin 12))}
    (valid : IsExtension firstCore extension) : extension.length ≤ 43 := by
  exact Nat.le_trans (extension_le_of_check (triples := firstTriples) (by decide +kernel) valid)
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem extension_of_secondCore {extension : List (List (Fin 12))}
    (valid : IsExtension secondCore extension) : extension.length ≤ 43 := by
  exact Nat.le_trans (extension_le_of_check (triples := secondTriples) (by decide +kernel) valid)
    (by decide +kernel)

/-- After relabeling a size-80 shortening to either representative, the
    full code has at most 123 words. -/
theorem total_le_of_representative {core extension : List (List (Fin 12))}
    (representative : core = firstCore ∨ core = secondCore)
    (valid : IsExtension core extension) : core.length + extension.length ≤ 123 := by
  rcases representative with rfl | rfl
  · have size := firstCore_valid.1
    have bound := extension_of_firstCore valid
    omega
  · have size := secondCore_valid.1
    have bound := extension_of_secondCore valid
    omega

/-- A 129-word code must have a zero-shortening of size 80 if all
    13 zero-shortenings have size at most 80. Each word contributes
    eight to the sum of shortening sizes. -/
theorem some_shortening_has_eighty (counts : List Nat)
    (coordinates : counts.length = 13) (bound : ∀ c ∈ counts, c ≤ 80)
    (total : 8 * 129 ≤ counts.sum) : 80 ∈ counts := by
  by_cases found : 80 ∈ counts
  · exact found
  have smaller (c : Nat) (member : c ∈ counts) : c ≤ 79 := by
    have := bound c member
    have unequal : c ≠ 80 := fun equal => found (equal ▸ member)
    omega
  have sum_le {xs : List Nat} (hyp : ∀ x ∈ xs, x ≤ 79) : xs.sum ≤ 79 * xs.length := by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      have hx := hyp x List.mem_cons_self
      have hr := ih fun y member => hyp y (List.mem_cons_of_mem _ member)
      simp only [List.sum_cons, List.length_cons]
      omega
  exact (by have := sum_le smaller; omega)

end ConstantWeight13
