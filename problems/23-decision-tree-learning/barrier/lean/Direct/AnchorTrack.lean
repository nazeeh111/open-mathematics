import Direct.AnchorOrigin
import Direct.AnchorIsolate

/-! Marked monomials persist under restriction until the recorded constant suffices. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Field K]

/-- The tracked nonconstant terms and the larger auxiliary polynomial. -/
def marked (d : ℕ) (Y : Finset I) (f : Map I K) (E : Finset I)
    (H : Finset (Finset I)) : Prop :=
  (∀ U ∈ H, U ≠ ∅ ∧ U.card < d ∧
    cf (fixAt E Y (low (6*d) f)) U ≠ 0) ∧
  ∀ U ⊆ Y, U ≠ ∅ → cf (fixAt E Y (low (6*d) f)) U ≠ 0 → U ∈ H

variable [Fintype I]

def start (d : ℕ) (f : Map I K) :=
  univ.filter fun U : Finset I => U ≠ ∅ ∧ U.card < d ∧ cf f U ≠ 0

theorem initial {f : Map I K} {d : ℕ} {Y : Finset I}
    (clear : ∀ U ⊆ Y, d ≤ U.card → cf f U = 0) :
    marked d Y f ∅ (start d f) := by
  unfold marked
  rw [fix_empty]
  constructor
  · intro U h
    obtain ⟨_,ne,deg,nz⟩ := mem_filter.mp h
    exact ⟨ne,deg,by rw [cut_coeff,if_pos (show U.card < 6*d by omega)];exact nz⟩
  intro U sub ne nz
  rw [cut_coeff] at nz
  have n : cf f U ≠ 0 := fun eq => nz (by rw [eq];simp)
  have small : U.card < d := lt_of_not_ge fun k => n (clear _ sub k)
  exact mem_filter.mpr ⟨mem_univ _,ne,small,n⟩

def allowed (H : Finset (Finset I)) (Y : Finset I) (i : I) :=
  H.filter fun U => i ∉ U ∨ i ∈ Y

def advance (p : Map I K) (Y : Finset I) (H : Finset (Finset I)) (i : I) :=
  ((allowed H Y i).image fun U => U.erase i).filter fun U => U ≠ ∅ ∧ cf p U ≠ 0

omit [Fintype I] in
theorem carry {d : ℕ} {Y E : Finset I} {H : Finset (Finset I)} {f : Map I K}
    (h : marked d Y f E H) {i : I} (fresh : i ∉ E) :
    marked d Y f (insert i E) (advance (fixAt (insert i E) Y (low (6*d) f)) Y H i) := by
  constructor
  · intro U hu
    obtain ⟨mem,ne,nz⟩ := mem_filter.mp hu
    obtain ⟨V,v,rfl⟩ := mem_image.mp mem
    have size := (h.1 V (mem_filter.mp v).1).2.1
    exact ⟨ne,lt_of_le_of_lt (card_le_card (erase_subset _ _)) size,nz⟩
  intro U sub ne nz
  refine mem_filter.mpr ⟨mem_image.mpr ?_,ne,nz⟩
  obtain ⟨out,hn|⟨bit,hn⟩⟩ := parent fresh nz
  · exact ⟨U,mem_filter.mpr ⟨h.2 U sub ne hn,.inl out⟩,erase_eq_of_not_mem out⟩
  have inside : insert i U ⊆ Y := insert_subset_iff.mpr ⟨bit,sub⟩
  refine ⟨insert i U,mem_filter.mpr ⟨h.2 _ inside (by simp) hn,.inr bit⟩,?_⟩
  simp [out]

omit [Fintype I] in
theorem shrink (p : Map I K) (Y : Finset I) (H : Finset (Finset I)) (i : I) :
    (advance p Y H i).card ≤ (allowed H Y i).card :=
  (card_filter_le _ _).trans card_image_le

omit [Fintype I] in
theorem end_value {d : ℕ} {Y E : Finset I} {f : Map I K}
    (miss : ∀ U ⊆ Y, d ≤ U.card → cf f U = 0) (h : marked d Y f E ∅) :
    fixAt E Y (low (6*d) f) ∅ = f Y := by
  have eq : low (6*d) f Y = f Y := by
    rw [← inversion f Y,low]
    apply sum_congr rfl
    intro U hu
    split
    · rfl
    exact (miss _ (mem_powerset.mp hu) (by omega)).symm
  conv => rhs;rw [← eq,← at_input (low (6*d) f) E Y,← inversion (fixAt E Y (low (6*d) f)) Y]
  rw [sum_eq_single ∅]
  · simp [cf]
  · intro U hu ne
    by_contra! nz
    simpa using h.2 _ (mem_powerset.mp hu) ne nz
  simp

end Direct.Anchor
