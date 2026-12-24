import Direct.TollTravel

/-! A single arbitrary completion per transversal suffices even with an output cap. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {E : Finset (Finset I)}
    {U T : Finset I} {i : I}

/-- One maximal completion per link transversal suffices. The
completion need not be unique or chosen with the desired set in mind. -/
theorem complete (K : Finset (Finset I)) (start : K.Nonempty)
    (valid : ∀ A ∈ K, fullSet E A)
    (reach : ∀ A ∈ K, ∀ x ∉ A, ∀ B ⊆ A, minimalSet (faces E A x) B →
      ∃ W ∈ K, insert x (A \ B) ⊆ W) (b : fullSet E T) :
    T ∈ K := by
  obtain ⟨A,h,most⟩ := exists_max_image K (fun C => (C ∩ T).card) start
  by_cases c : T ⊆ A
  · exact (Subset.antisymm (b.2 _ c (valid A h).1) c) ▸ h
  obtain ⟨x,yes,out⟩ := not_subset.mp c
  obtain ⟨B,sub,d⟩ := shrink_hit (opposite_hits (U := A) b.1 yes)
  obtain ⟨W,w,g⟩ := reach A h x out B (sub.trans sdiff_subset) d
  exact (Nat.not_lt.mpr (most W w) (improves out yes sub g)).elim

theorem cap (K R : Finset (Finset I))
    (reach : ∀ B ∈ R, minimalSet (faces E U i) B ∧
      ∃ W ∈ K, freeSet E W ∧ insert i (U \ B) ⊆ W) :
    R.card ≤ K.card := by
  have h : R ⊆ K.image (fun W => U \ W) := by
    intro B hb
    obtain ⟨m,W,w,f,g⟩ := reach B hb
    exact mem_image.mpr ⟨W,w,recovered m.2 f g⟩
  exact (card_le_card h).trans card_image_le

end Direct.Toll
