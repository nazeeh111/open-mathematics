import Direct.SectionMaskTrial
import Direct.SectionMaskEquivalence
import Mathlib.Data.Finset.Sum

/-!
# A single comparison without a supplied partition

The oracle provides a matrix on a word over one coordinate type. The
algorithm receives a component, a mask, and word pairs over that same type.
It overwrites the component on both sides and tests one short window at a
time. For the proof only, split the coordinates into internal and exterior
ones. The very same test specializes to both comparisons proved above.
-/

open Finset
open UniformBarrier (Input)
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

open Growth (Word Block entries writeBits readBits)

variable {V C C' X H Y I J : Type} [Fintype X] [Fintype J] {k n r : ℕ}

private def passes (k n : ℕ) (L M : X → C → Matrix I J ℚ) : Prop :=
  ∃ a : Witness k C I, Fintype.card X ≤
    n * (univ.filter (fun x => rowRank (window k (L x) (M x) a) = k + 1)).card

/-- The actual test uses no classification of the coordinates. -/
def test (k n : ℕ) (oracle : Word V → Matrix I J ℚ) (component mask : Finset V)
    (draw : X → Word V × Word V) : Prop :=
  passes k n
    (fun x c => oracle (writeBits component c (draw x).1))
    (fun x c => oracle (writeBits component c (overwrite mask (draw x).1 (draw x).2)))

private theorem passes_map (p : C → C') (L M : X → C' → Matrix I J ℚ) :
    passes k n (fun x c => L x (p c)) (fun x c => M x (p c)) → passes k n L M := by
  rintro ⟨a, success⟩
  exact ⟨fun i => ((p (a i).1.1, (a i).1.2), (a i).2), success⟩

private theorem passes_onto {p : C → C'} (onto : Function.Surjective p)
    (L M : X → C' → Matrix I J ℚ) :
    passes k n (fun x c => L x (p c)) (fun x c => M x (p c)) ↔ passes k n L M := by
  refine ⟨passes_map p L M, ?_⟩
  choose q eq using onto
  intro yes
  apply passes_map q
  simp only [eq]
  exact yes

/-- Tagging coordinates for analysis, while keeping the oracle a function
of one complete word. -/
def oracle (f : I → Word H → Word Y → Fin r → Bool) (z : Word (H ⊕ Y)) : Block I r :=
  entries f (z ∘ Sum.inl) (z ∘ Sum.inr)

def words (x : Input (Coordinates H Y)) : Word (H ⊕ Y) × Word (H ⊕ Y) :=
  let z := unpack x
  (Sum.elim z.1 z.2.2.1, Sum.elim z.2.1 z.2.2.2)

private def leftAssignment (C : Finset H) (a : Word (C.disjSum (∅ : Finset Y))) : Word C :=
  fun i => a ⟨.inl i.val, inl_mem_disjSum.mpr i.property⟩

private def rightAssignment (E : Finset Y) (a : Word ((∅ : Finset H).disjSum E)) : Word E :=
  fun i => a ⟨.inr i.val, inr_mem_disjSum.mpr i.property⟩

private theorem left_onto (C : Finset H) : Function.Surjective (leftAssignment (Y := Y) C) := by
  intro c
  refine ⟨fun i => Sum.elim (writeBits C c (fun _ => false)) (fun _ => false) i.val, ?_⟩
  funext j
  simp only [leftAssignment, Sum.elim_inl, writeBits, dif_pos j.property]

private theorem right_onto (E : Finset Y) : Function.Surjective (rightAssignment (H := H) E) := by
  intro c
  refine ⟨fun i => Sum.elim (fun _ => false) (writeBits E c (fun _ => false)) i.val, ?_⟩
  funext j
  simp only [rightAssignment, Sum.elim_inr, writeBits, dif_pos j.property]

private theorem split_overwrite (D : Finset H) (E : Finset Y) (x : Input (Coordinates H Y)) :
    overwrite (D.disjSum E) (words x).1 (words x).2 =
      Sum.elim (overwrite D (unpack x).1 (unpack x).2.1)
        (overwrite E (unpack x).2.2.1 (unpack x).2.2.2) := by
  funext i
  cases i with
  | inl i =>
      by_cases h : i ∈ D
      · have hm : Sum.inl i ∈ D.disjSum E := inl_mem_disjSum.mpr h
        simp only [words, overwrite, writeBits, readBits, Sum.elim_inl, dif_pos hm, dif_pos h]
      · have hm : Sum.inl i ∉ D.disjSum E := mt inl_mem_disjSum.mp h
        simp only [words, overwrite, writeBits, Sum.elim_inl, dif_neg hm, dif_neg h]
  | inr i =>
      by_cases h : i ∈ E
      · have hm : Sum.inr i ∈ D.disjSum E := inr_mem_disjSum.mpr h
        simp only [words, overwrite, writeBits, readBits, Sum.elim_inr, dif_pos hm, dif_pos h]
      · have hm : Sum.inr i ∉ D.disjSum E := mt inr_mem_disjSum.mp h
        simp only [words, overwrite, writeBits, Sum.elim_inr, dif_neg hm, dif_neg h]

private theorem oracle_left (f : I → Word H → Word Y → Fin r → Bool) (C : Finset H)
    (c : Word (C.disjSum (∅ : Finset Y))) (h : Word H) (y : Word Y) :
    oracle f (writeBits _ c (Sum.elim h y)) = entries f (writeBits C (leftAssignment C c) h) y := by
  unfold oracle
  refine congrArg₂ (entries f) ?_ ?_
  · funext i
    by_cases hi : i ∈ C
    · have mem : Sum.inl i ∈ C.disjSum (∅ : Finset Y) := inl_mem_disjSum.mpr hi
      simp only [Function.comp_apply, writeBits, leftAssignment, dif_pos hi, dif_pos mem]
    · have out : Sum.inl i ∉ C.disjSum (∅ : Finset Y) := mt inl_mem_disjSum.mp hi
      simp only [Function.comp_apply, writeBits, dif_neg hi, dif_neg out, Sum.elim_inl]
  · funext i
    have out : Sum.inr i ∉ C.disjSum (∅ : Finset Y) := mt inr_mem_disjSum.mp (not_mem_empty _)
    simp only [Function.comp_apply, writeBits, dif_neg out, Sum.elim_inr]

private theorem oracle_right (f : I → Word H → Word Y → Fin r → Bool) (E : Finset Y)
    (c : Word ((∅ : Finset H).disjSum E)) (h : Word H) (y : Word Y) :
    oracle f (writeBits _ c (Sum.elim h y)) = entries f h (writeBits E (rightAssignment E c) y) := by
  unfold oracle
  refine congrArg₂ (entries f) ?_ ?_
  · funext i
    have out : Sum.inl i ∉ (∅ : Finset H).disjSum E := mt inl_mem_disjSum.mp (not_mem_empty _)
    simp only [Function.comp_apply, writeBits, dif_neg out, Sum.elim_inl]
  · funext i
    by_cases hi : i ∈ E
    · have mem : Sum.inr i ∈ (∅ : Finset H).disjSum E := inr_mem_disjSum.mpr hi
      simp only [Function.comp_apply, writeBits, rightAssignment, dif_pos hi, dif_pos mem]
    · have out : Sum.inr i ∉ (∅ : Finset H).disjSum E := mt inr_mem_disjSum.mp hi
      simp only [Function.comp_apply, writeBits, dif_neg hi, dif_neg out, Sum.elim_inr]

private theorem merge_overwrite (E : Finset Y) (u v : Word Y) :
    merge E (((merge E).symm u).1, ((merge E).symm v).2) = overwrite E u v := by
  funext i
  by_cases h : i ∈ E
  · rw [merge_fresh h, overwrite, writeBits, dif_pos h]
    rfl
  · rw [merge_shared h, overwrite, writeBits, dif_neg h]
    rfl

private theorem merge_write (E : Finset Y) (u : Word Y) (c : Word E) :
    merge E (((merge E).symm u).1, c) = writeBits E c u := by
  funext i
  by_cases h : i ∈ E
  · rw [merge_fresh h, writeBits, dif_pos h]
  · rw [merge_shared h, writeBits, dif_neg h]
    rfl

variable [Fintype H] [Fintype Y]

/-- The internal proof applies to the unsplit oracle test. -/
theorem test_internal (f : I → Word H → Word Y → Fin r → Bool)
    (C D : Finset H) (E : Finset Y) (W : X → Input (Coordinates H Y)) :
    test k n (oracle f) (C.disjSum ∅) (D.disjSum E) (fun x => words (W x)) ↔
      sampled k n (entries f) C D E (fun x => (splitSeed E (unpack (W x))).1) := by
  unfold test
  simp only [split_overwrite]
  simp only [words, oracle_left]
  rw [passes_onto (left_onto (Y := Y) C)
    (fun x c => entries f (writeBits C c (unpack (W x)).1) (unpack (W x)).2.2.1)
    (fun x c => entries f (writeBits C c (overwrite D (unpack (W x)).1 (unpack (W x)).2.1))
      (overwrite E (unpack (W x)).2.2.1 (unpack (W x)).2.2.2))]
  simp only [passes, sampled, observedCount, windowEvent, mem_filter, mem_univ, true_and,
    splitSeed, Equiv.coe_fn_mk, Prod.mk.eta, Equiv.apply_symm_apply, merge_overwrite]

private theorem write_complement (E : Finset Y) (c : Word E) (u v : Word Y) :
    writeBits E c (overwrite (univ \ E) u v) = writeBits E c v := by
  funext i
  by_cases hi : i ∈ E <;> simp [writeBits, overwrite, readBits, hi]

/-- For an exterior component all the other exterior positions are fresh.
The test remains the same procedure on the very same complete word pairs. -/
theorem test_exterior (f : I → Word H → Word Y → Fin r → Bool)
    (D : Finset H) (E : Finset Y) (W : X → Input (Coordinates H Y)) :
    test k n (oracle f) ((∅ : Finset H).disjSum E) (D.disjSum (univ \ E)) (fun x => words (W x)) ↔
      externalTest k n (exteriorBlocks f E) (overwrite D)
        (fun x => (exteriorSeed E (W x)).1) := by
  unfold test
  simp only [split_overwrite]
  simp only [words, oracle_right, write_complement]
  rw [passes_onto (right_onto (H := H) E)
    (fun x c => entries f (unpack (W x)).1 (writeBits E c (unpack (W x)).2.2.1))
    (fun x c => entries f (overwrite D (unpack (W x)).1 (unpack (W x)).2.1)
      (writeBits E c (unpack (W x)).2.2.2))]
  have selected (h : Word H) (y : Word Y) :
      exteriorBlocks f E h ((merge E).symm y).1 = fun c => entries f h (writeBits E c y) := by
    funext c
    rw [exteriorBlocks, merge_write]
  simp only [passes, externalTest, observedCount, externalWindow, mem_filter, mem_univ,
    true_and, exteriorSeed, Equiv.coe_fn_mk, selected]

/-- On any sample certified by the counting or discrepancy arguments,
the single oracle test detects exactly the original tall coefficient
witnesses on the visible internal mask. -/
theorem test_iff_internal_witness {f : I → Word H → Word Y → Fin r → Bool}
    {L : Word H → Block I r} {W : X → Input (Coordinates H Y)}
    (ok : AllCorrect L (entries f) n (fun x => unpack (W x)))
    (pos : 0 < Growth.height L) {C : Finset H}
    (cap : Growth.height (Growth.stack L C) ≤ Growth.height L)
    (D : Finset H) (E : Finset Y) :
    test (Growth.height L) n (oracle f) (C.disjSum ∅) (D.disjSum E) (fun x => words (W x)) ↔
      Positive (Growth.height L) (blocks L C) (overwrite (D ∩ Growth.target L)) := by
  rw [test_internal, ok C cap D E]
  unfold Positive
  exact exists_congr fun h => exists_congr fun h' =>
    (tall_iff_short pos (blocks L C h) (blocks L C (overwrite (D ∩ Growth.target L) h h'))).symm

theorem test_new_target {f : I → Word H → Word Y → Fin r → Bool}
    {L : Word H → Block I r} {W : X → Input (Coordinates H Y)}
    (ok : AllCorrect L (entries f) n (fun x => unpack (W x)))
    {C D : Finset H} {E E' : Finset Y} {i : H}
    (cap : Growth.height (Growth.stack L C) ≤ Growth.height L)
    (no : ¬ test (Growth.height L) n (oracle f) (C.disjSum ∅) (D.disjSum E)
      (fun x => words (W x)))
    (yes : test (Growth.height L) n (oracle f) (C.disjSum ∅) ((insert i D).disjSum E')
      (fun x => words (W x))) :
    i ∈ Growth.target L ∧ i ∉ D := by
  rw [test_internal] at no yes
  exact ok.new_target cap no yes

end Direct.Section.Mask
