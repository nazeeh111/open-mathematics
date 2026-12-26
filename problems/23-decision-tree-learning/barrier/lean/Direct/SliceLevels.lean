import Direct.SliceEstimate

/-! A bound for adjacent alternation levels and the strict progress argument. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {X R I : Type} [DecidableEq X] [Fintype X] [Ring R]
    {H Z : I → Finset X} {J : Finset I} {a M t : ℕ}
    {w : I → R} {A B : Finset (Finset X)}

/-- In the last two levels every extension of a penultimate maximum
meets an upper witness. Thus the cover has to list the point itself. -/
theorem last_two (pos : 1 ≤ M) (cost : J.card ≤ M)
    (low : ∀ x ∈ A, ∃ P ⊆ x, P.card ≤ a ∧
      ∀ y, P ⊆ y → y ⊆ x → expansion J H Z w y ≠ 0)
    (high : ∀ P ∈ B, P.card ≤ a ∧ ∀ y, P ⊆ y → expansion J H Z w y = 0)
    (final : ∀ x ∈ A, ∀ y, x ⊆ y → (∀ P ∈ B, ¬P ⊆ y) → x = y) :
    A.card ≤ (8*M)^(exponent a) := by
  have h : (∑ j ∈ J, ∏ _x ∈ H j ∪ Z j, (1:ℕ)) ≤ M := by simpa using cost
  obtain ⟨D,c,s,b⟩ := interpolation (p := fun _ => 1) (by simp) pos h low high
  have sub : A ⊆ D := by
    intro i hi
    obtain ⟨y,m,e⟩ := c i hi
    rw [final i hi y e (s y m)]
    exact m
  exact (card_le_card sub).trans (by simpa using b)

/-- A chain with t changes must attain both last levels, even if
the chain is entirely inside a smaller face. -/
theorem must_hit (r : ℕ → ℕ) (steps : ∀ i, i < t → r i < r (i+1))
    (upper : r t ≤ t) :
    ∀ j, j ≤ t → r j = j := by
  have lb : ∀ i, i ≤ t → i ≤ r i := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro p
      exact (Nat.succ_le_succ (ih (by omega))).trans (steps i p)
  have gap : ∀ i, i ≤ t → ∀ j, j ≤ i → r j+i ≤ r i+j := by
    intro i
    induction i with
    | zero =>
      intro _ j hj
      rw [Nat.eq_zero_of_le_zero hj]
    | succ i ih =>
      intro p j hj
      by_cases e : j = i+1
      · rw [e]
      have ind := ih (by omega) j (by omega)
      have step := steps i p
      omega
  intro j h
  have := gap t le_rfl j h
  exact Nat.le_antisymm (by omega) (lb j h)

end Direct.Slice
