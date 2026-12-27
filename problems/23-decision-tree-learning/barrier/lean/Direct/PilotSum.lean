import Direct.PilotBranch

/-! The cost of all phases with distinct widths. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

/-- Number of simulations for a width in quarter units. -/
def copies : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | _ => 0

variable {I : Type} [DecidableEq I] {A : Finset I} {w p : I → ℕ} {d a : ℕ}

omit [DecidableEq I] in
theorem eight (inj : Set.InjOn w (A : Set I)) (s : ∀ i ∈ A, 1 ≤ w i ∧ w i ≤ 4) :
    (∑ i ∈ A, copies (w i)) ≤ 8 := by
  have sub : A.image w ⊆ ({1,2,3,4} : Finset ℕ) := by
    intro j h
    obtain ⟨k,b,rfl⟩ := mem_image.mp h
    have e := s k b
    simp only [mem_insert,mem_singleton]
    omega
  calc
    _ = ∑ j ∈ A.image w, copies j := (sum_image inj).symm
    _ ≤ ∑ j ∈ ({1,2,3,4} : Finset ℕ), copies j := sum_le_sum_of_subset sub
    _ = 8 := by decide

omit [DecidableEq I] in
theorem eighteen (inj : Set.InjOn w (A : Set I)) (s : ∀ i ∈ A, 1 ≤ w i ∧ w i ≤ 4)
    (caps : ∀ i ∈ A, p i ≤ copies (w i)*(d+1)) (nz : 1 ≤ d) (data : a ≤ 2) :
    (∑ i ∈ A, p i) + a ≤ 18*d := by
  have h := sum_le_sum caps
  rw [← sum_mul] at h
  have b := h.trans (Nat.mul_le_mul_right _ (eight inj s))
  omega

end Direct.Pilot
