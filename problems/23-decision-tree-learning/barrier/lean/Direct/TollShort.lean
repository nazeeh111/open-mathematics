import Direct.CrownPort

/-! Positive-certificate length falls once for each mandatory continuation past a zero exit. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {f : Fb I} {k : ℕ} {i : I} {a b : Bool}

/-- Each positive input has a short certificate. -/
def short (f : Fb I) (k : ℕ) : Prop :=
  ∀ x, f x = true → ∃ A : Finset I, A.card ≤ k ∧
    ∀ y : Input I, (∀ j ∈ A, x j = y j) → f y = true

omit [DecidableEq I] in
theorem short.pos (s : short f k) (p : live f) : 1 ≤ k := by
  obtain ⟨x,q⟩ := live_values p true
  obtain ⟨y,r⟩ := live_values p false
  obtain ⟨A,c,h⟩ := s x q
  have ne : A ≠ ∅ := by
    rintro e
    have v := h y (by simp [e])
    rw [r] at v
    contradiction
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  omega

theorem short.limit (s : short f k) (i : I) (a : Bool) : short (atBit f i a) k := by
  intro x hx
  obtain ⟨A,c,h⟩ := s (Crown.pin x i a) hx
  refine ⟨A,c,?_⟩
  intro y hy
  apply h
  intro j hj
  by_cases same : j = i <;> simp [Crown.pin,same,hy j hj]

theorem short.spend (s : short f k) (e : atBit f i b = Crown.flat false) (a : Bool) :
    short (atBit f i a) (k-1) := by
  intro x hx
  obtain ⟨A,c,h⟩ := s (Crown.pin x i a) hx
  have hi : i ∈ A := by
    by_contra absent
    have v : atBit f i b x = true := by
      apply h
      intro j hj
      have n : j ≠ i := by rintro rfl; exact absent hj
      simp [Crown.pin,n]
    rw [e] at v
    contradiction
  refine ⟨A.erase i,by rw [card_erase_of_mem hi]; omega,?_⟩
  intro y hy
  apply h
  intro j hj
  by_cases same : j = i
  · simp [Crown.pin,same]
  simp [Crown.pin,same,hy j (mem_erase.mpr ⟨same,hj⟩)]

end Direct.Toll
