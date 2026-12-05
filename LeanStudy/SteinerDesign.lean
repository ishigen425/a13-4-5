import Std

/-!
# Steiner systems and packings

The open case `S(4,5,21)` needs 1,197 blocks, since each block covers five of
the 5,985 four-sets. A near-completion observation, currently informal, is that
a packing with 1,195 blocks already suffices. Each triple starts in 18 four-sets,
and each block through the triple covers two. Each point starts in 1,140
four-sets, and each block through it covers four. Thus the ten uncovered
four-sets have even triple degrees and point degrees divisible by four. Some point
`x` has degree four, since otherwise the 40 incidences would give at most five
active points, which support at most five distinct four-sets. The four triples
obtained by deleting `x` are all the triples of a four-set `Q`. Each pair in
one chosen triple must repeat in a different triple. Pairing each original
point with a new point forces those three other triples to use the same new point.
If `Q` were covered, each of its four triples would need a distinct uncovered
four-set besides its extension by `x`. Each point in `Q` would then have degree
at least six and hence eight. The last two uncovered four-sets would both
have to contain `Q`, which is impossible. Adding `Q ∪ {x}` leaves five
uncovered four-sets. Each active point has degree four, so the five remaining
four-sets are exactly those on the five active points, giving the last block.

## Equitable coloring of the Johnson graph

The existence question is equivalent to an equitable two-coloring of the
Johnson graph J(21,6) in which a red vertex has 35 red neighbors and a
blue vertex has 30 red neighbors. Vertices are six-sets and neighbors
share a five-set.

For the forward direction, specialize Theorem 9(1) of
[Mogilnykh](https://doi.org/10.37236/10083). Given a Steiner system,
color a six-set red when it contains a block.
Let `r(S)` be the number of red six-sets containing a five-set `S`.
If `S` is a block then `r(S)=16`. Otherwise its five four-faces extend
to blocks using five distinct extra points, so `r(S)=5`. Two of those
blocks using the same extra point would share a four-set. For a six-set
`T`, the sum of `r(S)` over its five-faces counts red neighbors and
also counts `T` itself six times if red. A blue six-set has no block
and a red six-set has exactly one, so the sums are 30 and 41.
The red-neighbor counts are therefore 30 and 35, respectively.

Conversely, let `r(S)` be the counts from such a coloring and set
`f(S)=r(S)-5` modulo 11. Then the sum of `f` over the five-faces
of every six-set vanishes. Fix a five-set `S` inside any eleven-set
`Q`, and let `x_j` sum `f(U)` over five-sets `U` in `Q` with
`|U ∩ S|=j`. Summing the equations over six-sets in `Q` with this
same intersection size gives
`(j+1)x_j + (6-j)x_{j-1} = 0` modulo 11, with `x_{-1}=0`.
Every `j+1` for `0 ≤ j ≤ 5` is invertible, so `x_5=f(S)=0`.
Thus `r(S)` is either 5 or 16. Each six-set contains exactly one of
the five-sets with `r(S)=16` if red and zero if blue, so the selected
five-sets form a packing. Counting red-blue edges gives red fraction
`6/17`, and each selected block lies in 16 red six-sets. The packing
therefore has 1,197 blocks and covers every four-set.
-/

namespace SteinerDesign

/-- Enumerate the sublists of the specified length. -/
def subsetsOfSize {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | size + 1, point :: rest =>
      (subsetsOfSize size rest).map (point :: ·) ++ subsetsOfSize (size + 1) rest

theorem mem_subsetsOfSize {α : Type} {size : Nat} {points selected : List α} :
    selected ∈ subsetsOfSize size points ↔ selected.Sublist points ∧ selected.length = size := by
  induction points generalizing size selected with
  | nil => cases size <;> cases selected <;> simp [subsetsOfSize]
  | cons point rest ih =>
    cases size with
    | zero => cases selected <;> simp [subsetsOfSize]
    | succ size =>
      constructor
      · intro mem
        rcases List.mem_append.mp mem with mem_head | mem_rest
        · obtain ⟨tail, tail_mem, rfl⟩ := List.mem_map.mp mem_head
          obtain ⟨contained, length_eq⟩ := ih.mp tail_mem
          exact ⟨contained.cons_cons point, by simp [length_eq]⟩
        · obtain ⟨contained, length_eq⟩ := ih.mp mem_rest
          exact ⟨contained.cons point, length_eq⟩
      · rintro ⟨contained, length_eq⟩
        cases contained with
        | cons _ tail =>
          exact List.mem_append.mpr (.inr (ih.mpr ⟨tail, length_eq⟩))
        | cons_cons _ tail =>
          exact List.mem_append.mpr (.inl (List.mem_map.mpr
            ⟨_, ih.mpr ⟨tail, by simpa using length_eq⟩, rfl⟩))

private theorem nodup_subsetsOfSize {α : Type} {points : List α}
    (distinct : points.Nodup) (size : Nat) : (subsetsOfSize size points).Nodup := by
  induction points generalizing size with
  | nil => cases size <;> simp [subsetsOfSize]
  | cons point rest ih =>
    cases size with
    | zero => simp [subsetsOfSize]
    | succ size =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
      rw [subsetsOfSize, List.nodup_append]
      refine ⟨?_, ih tail _, ?_⟩
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact (List.nodup_iff_pairwise_ne.mp (ih tail size)).imp
          (fun unequal equal => unequal (List.cons.inj equal).2)
      · intro a ha b hb equal
        obtain ⟨part, _, rfl⟩ := List.mem_map.mp ha
        have included := (mem_subsetsOfSize.mp hb).1
        exact fresh (included.subset (by simp [← equal]))

private theorem length_subsetsOfSize_congr {α β : Type} {points : List α}
    {other : List β} (equal : points.length = other.length) (size : Nat) :
    (subsetsOfSize size points).length = (subsetsOfSize size other).length := by
  induction points generalizing other size with
  | nil =>
    cases other <;> cases size <;> simp_all [subsetsOfSize]
  | cons point rest ih =>
    cases other with
    | nil => simp at equal
    | cons next remaining =>
      have tails : rest.length = remaining.length := by simpa using equal
      cases size with
      | zero => simp [subsetsOfSize]
      | succ size => simp [subsetsOfSize, ih tails]

private def WellFormedBlocks (k v : Nat) (blocks : List (List (Fin v))) : Prop :=
  blocks.Nodup ∧
  ∀ block ∈ blocks, block.Sublist (List.finRange v) ∧ block.length = k

private def coverage {v : Nat} (blocks : List (List (Fin v)))
    (points : List (Fin v)) : Nat :=
  (blocks.filter (fun block => decide (points.Sublist block))).length

private theorem sum_coverage_cons {v : Nat} (block : List (Fin v))
    (blocks faces : List (List (Fin v))) :
    (faces.map (coverage (block :: blocks))).sum =
      (faces.filter (fun face => decide (face.Sublist block))).length +
        (faces.map (coverage blocks)).sum := by
  induction faces with
  | nil => rfl
  | cons face rest ih =>
    by_cases included : face.Sublist block <;>
      simp [coverage, included, List.sum_cons, ih, Nat.add_left_comm, Nat.add_comm,
        Nat.add_assoc] at *

private theorem four_faces_in_block {block : List (Fin 21)}
    (included : block.Sublist (List.finRange 21)) (size : block.length = 5) :
    ((subsetsOfSize 4 (List.finRange 21)).filter
      (fun face => decide (face.Sublist block))).length = 5 := by
  let inside := (subsetsOfSize 4 (List.finRange 21)).filter
    (fun face => decide (face.Sublist block))
  have inside_distinct : inside.Nodup :=
    List.filter_sublist.nodup (nodup_subsetsOfSize (List.nodup_finRange 21) 4)
  have perm : inside.Perm (subsetsOfSize 4 block) := by
    apply (List.perm_ext_iff_of_nodup inside_distinct
      (nodup_subsetsOfSize (included.nodup (List.nodup_finRange 21)) 4)).mpr
    intro face
    simp only [inside, List.mem_filter, mem_subsetsOfSize, decide_eq_true_eq]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨h.1.trans included, h.2⟩, h.1⟩
  calc
    inside.length = (subsetsOfSize 4 block).length := perm.length_eq
    _ = (subsetsOfSize 4 (List.finRange 5)).length :=
      length_subsetsOfSize_congr (by simpa using size) 4
    _ = 5 := by decide +kernel

private theorem total_four_face_coverage (blocks : List (List (Fin 21)))
    (well_formed : ∀ block ∈ blocks, block.Sublist (List.finRange 21) ∧ block.length = 5) :
    ((subsetsOfSize 4 (List.finRange 21)).map (coverage blocks)).sum = 5 * blocks.length := by
  induction blocks with
  | nil =>
    have zero (faces : List (List (Fin 21))) : (faces.map (coverage [])).sum = 0 := by
      induction faces <;> simp_all [coverage]
    simp [zero]
  | cons block rest ih =>
    obtain ⟨included, size⟩ := well_formed block (by simp)
    rw [sum_coverage_cons, four_faces_in_block included size,
      ih (fun b hb => well_formed b (List.mem_cons_of_mem _ hb)), List.length_cons]
    omega

private theorem length_le_sum_of_positive (counts : List Nat)
    (positive : ∀ n ∈ counts, 0 < n) : counts.length ≤ counts.sum := by
  induction counts with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    have head_pos := positive head (by simp)
    have tail := ih (fun n hn => positive n (List.mem_cons_of_mem _ hn))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Positive counts averaging one are individually one. -/
theorem all_one_of_positive_and_sum_eq_length (counts : List Nat)
    (positive : ∀ n ∈ counts, 0 < n) (total : counts.sum = counts.length) :
    ∀ n ∈ counts, n = 1 := by
  induction counts with
  | nil => simp
  | cons head rest ih =>
    have head_pos := positive head (by simp)
    have tail_pos : ∀ n ∈ rest, 0 < n := fun n hn => positive n (List.mem_cons_of_mem _ hn)
    have tail_le := length_le_sum_of_positive rest tail_pos
    simp only [List.sum_cons, List.length_cons] at total
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · omega
    · exact ih tail_pos (by omega) n hn

/-- Blocks are increasing lists of points. Counting list entries counts
distinct blocks because the list of blocks has no duplicates. -/
def IsSteinerSystem (t k v : Nat) (blocks : List (List (Fin v))) : Prop :=
  WellFormedBlocks k v blocks ∧
  ∀ points : List (Fin v), points.Sublist (List.finRange v) → points.length = t →
    coverage blocks points = 1

/-- In a packing each `t`-set occurs in at most one block. -/
def IsSteinerPacking (t k v : Nat) (blocks : List (List (Fin v))) : Prop :=
  WellFormedBlocks k v blocks ∧
  ∀ points : List (Fin v), points.Sublist (List.finRange v) → points.length = t →
    coverage blocks points ≤ 1

private def checkCoverage (t k v : Nat) (blocks : List (List (Fin v)))
    (accept : Nat → Bool) : Bool :=
  decide blocks.Nodup &&
  blocks.all (fun block => decide (block.Sublist (List.finRange v) ∧ block.length = k)) &&
  (subsetsOfSize t (List.finRange v)).all
    (fun points => accept (coverage blocks points))

/-- Check a candidate collection of blocks by enumerating all `t`-subsets. -/
def check (t k v : Nat) (blocks : List (List (Fin v))) : Bool :=
  checkCoverage t k v blocks (fun count => decide (count = 1))

/-- Check the weaker packing condition for an incomplete collection of blocks. -/
def checkPacking (t k v : Nat) (blocks : List (List (Fin v))) : Bool :=
  checkCoverage t k v blocks (fun count => decide (count ≤ 1))

/-- Check the middle layer of the three seven-cycles, including every mixed face. -/
def checkCyclicMiddle21 (blocks : List (List (Fin 21))) : Bool :=
  let hasCycle := fun (face : List (Fin 21)) i => face.any fun p => p.val / 7 == i
  let middleShape := fun (block : List (Fin 21)) =>
    ((List.range 3).map (fun i => (block.filter fun p => p.val / 7 == i).length)).mergeSort
  decide blocks.Nodup &&
  blocks.all (fun block =>
    let shape := middleShape block
    decide (block.Sublist (List.finRange 21) ∧ block.length = 5) &&
      (shape == [1, 1, 3] || shape == [1, 2, 2])) &&
  (subsetsOfSize 4 (List.finRange 21)).all (fun face =>
    let count := coverage blocks face
    if (List.range 3).all (hasCycle face) then count == 1 else count ≤ 1)

/-- Check the three-apex normalization, with mandatory faces through matched pairs
    and faces containing at least the specified number of apices. -/
def checkMatchedPairLayer21 (minimumApices : Nat) (blocks : List (List (Fin 21))) : Bool :=
  let hasPair := fun (face : List (Fin 21)) =>
    (List.finRange 9).any fun i =>
      face.contains ⟨i.val, by omega⟩ && face.contains ⟨i.val + 9, by omega⟩
  let hasAllAnchors := (List.finRange 9).all fun i =>
    blocks.contains [⟨i.val, by omega⟩, ⟨i.val + 9, by omega⟩, 18, 19, 20]
  hasAllAnchors && decide blocks.Nodup &&
  blocks.all (fun block => decide (block.Sublist (List.finRange 21) ∧ block.length = 5)) &&
  (subsetsOfSize 4 (List.finRange 21)).all (fun face =>
    let count := coverage blocks face
    if hasPair face || minimumApices ≤ (face.filter fun p => 18 ≤ p.val).length then count == 1
    else count ≤ 1)

/-- Check a packing with both distinguished point links and all core faces through
    the triples shared by those links covered. -/
def checkSharedLinePacking21 (blocks : List (List (Fin 21))) : Bool :=
  let atApex (face : List (Fin 21)) := face.any fun point => point.val ≥ 19
  let lines := (blocks.filter fun block => block.contains 19 && block.contains 20).map
    (fun block => block.filter fun point => point.val < 19)
  let faces := subsetsOfSize 4 (List.finRange 21)
  let marked := faces.filter fun face =>
    !atApex face && lines.any (fun line => line.isSublist face)
  decide blocks.Nodup &&
  blocks.all (fun block => decide (block.Sublist (List.finRange 21) ∧ block.length = 5)) &&
  lines.length == 57 && marked.length == 912 &&
  faces.all (fun face =>
    let count := coverage blocks face
    if atApex face || marked.contains face then count == 1 else count ≤ 1)

/-- Check odd incidence at each four-set, the target of parity-preserving search. -/
def checkOddCover21 (blocks : List (List (Fin 21))) : Bool :=
  checkCoverage 4 5 21 blocks (fun count => decide (count % 2 = 1))

theorem check_eq_true_iff (t k v : Nat) (blocks : List (List (Fin v))) :
    check t k v blocks = true ↔ IsSteinerSystem t k v blocks := by
  simp only [check, checkCoverage, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    mem_subsetsOfSize, IsSteinerSystem, WellFormedBlocks, and_imp]

theorem checkPacking_eq_true_iff (t k v : Nat) (blocks : List (List (Fin v))) :
    checkPacking t k v blocks = true ↔ IsSteinerPacking t k v blocks := by
  simp only [checkPacking, checkCoverage, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    mem_subsetsOfSize, IsSteinerPacking, WellFormedBlocks, and_imp]

/-- Test whether every block through one four-set conflicts with a retained block. -/
def checkBlockedFace {v : Nat} (retained : List (List (Fin v))) (face : List (Fin v)) : Bool :=
  decide (face.Sublist (List.finRange v) ∧ face.length = 4) &&
    (subsetsOfSize 5 (List.finRange v)).all (fun candidate =>
      !decide (face.Sublist candidate) ||
        (subsetsOfSize 4 candidate).any (fun shared =>
          retained.any (fun previous => decide (previous ≠ candidate ∧ shared.Sublist previous))))

/-- A blocked four-set rules out every system that contains the retained blocks. -/
theorem no_system_of_blocked_face {v : Nat} {retained blocks : List (List (Fin v))}
    {face : List (Fin v)} (blocked : checkBlockedFace retained face = true)
    (included : retained ⊆ blocks) : ¬ IsSteinerSystem 4 5 v blocks := by
  intro system
  simp only [checkBlockedFace, Bool.and_eq_true, decide_eq_true_eq] at blocked
  obtain ⟨⟨valid, size⟩, blocked⟩ := blocked
  obtain ⟨candidate, only⟩ := List.length_eq_one_iff.mp (system.2 face valid size)
  have covered : candidate ∈ blocks.filter (fun block => decide (face.Sublist block)) := by
    rw [only]
    simp
  obtain ⟨candidate_mem, contains⟩ := List.mem_filter.mp covered
  have enumerated := mem_subsetsOfSize.mpr (system.1.2 candidate candidate_mem)
  have choice := List.all_eq_true.mp blocked candidate enumerated
  rw [contains] at choice
  simp only [Bool.not_true, Bool.false_or] at choice
  obtain ⟨shared, in_candidate, conflict⟩ := List.any_eq_true.mp choice
  obtain ⟨previous, in_retained, collision⟩ := List.any_eq_true.mp conflict
  obtain ⟨different, in_previous⟩ := of_decide_eq_true collision
  obtain ⟨in_candidate, shared_size⟩ := mem_subsetsOfSize.mp in_candidate
  have covered_shared := system.2 shared (in_candidate.trans (system.1.2 candidate candidate_mem).1)
    shared_size
  obtain ⟨unique, unique_eq⟩ := List.length_eq_one_iff.mp covered_shared
  change blocks.filter shared.isSublist = [unique] at unique_eq
  have first := List.mem_filter.mpr ⟨candidate_mem, decide_eq_true in_candidate⟩
  have second := List.mem_filter.mpr ⟨included in_retained, decide_eq_true in_previous⟩
  rw [unique_eq] at first second
  simp only [List.mem_singleton] at first second
  exact different (second.trans first.symm)

set_option maxRecDepth 12000 in
/-- An odd cover of exactly 1,197 blocks already covers every four-set once. -/
theorem steiner_of_odd_cover21 (blocks : List (List (Fin 21)))
    (cardinality : blocks.length = 1197) (odd : checkOddCover21 blocks = true) :
    IsSteinerSystem 4 5 21 blocks := by
  simp only [checkOddCover21, checkCoverage, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at odd
  obtain ⟨⟨distinct, well_formed⟩, coverage_odd⟩ := odd
  let allFaces := subsetsOfSize 4 (List.finRange 21)
  let counts := allFaces.map (coverage blocks)
  have faces_cardinality : allFaces.length = 5985 := by decide +kernel
  have total : counts.sum = counts.length := by
    change (allFaces.map (coverage blocks)).sum = (allFaces.map (coverage blocks)).length
    rw [total_four_face_coverage blocks well_formed, cardinality, List.length_map, faces_cardinality]
  have positive : ∀ n ∈ counts, 0 < n := by
    intro n hn
    obtain ⟨face, mem, rfl⟩ := List.mem_map.mp hn
    have := coverage_odd face mem
    omega
  refine ⟨⟨distinct, well_formed⟩, ?_⟩
  intro face included len
  have mem : face ∈ allFaces := mem_subsetsOfSize.mpr ⟨included, len⟩
  exact all_one_of_positive_and_sum_eq_length counts positive total _
    (List.mem_map.mpr ⟨face, mem, rfl⟩)

/-- The existence question for the Steiner quintuple system on 21 points. -/
def QuintupleSystem21Exists : Prop :=
  ∃ blocks : List (List (Fin 21)), IsSteinerSystem 4 5 21 blocks

end SteinerDesign
