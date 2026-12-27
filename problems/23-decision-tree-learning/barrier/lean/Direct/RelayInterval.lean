import Direct.PilotBranch

/-! An empty interval among r+1 adjacent price ranges. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} {S : Finset I} {w : I → ℕ}
  {r q i j : ℕ}

/-- Logarithmic upper endpoint at the specified scale. -/
def cut (q r j : ℕ) := q * (r+2)^j

theorem next (q r j : ℕ) : cut q r (j+1) = (r+2)*cut q r j := by
  unfold cut
  rw [pow_succ]
  ac_rfl

theorem ordered (q r : ℕ) : Monotone (cut q r) :=
  fun _ _ h => Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by omega) h)

theorem clean (few : S.card ≤ r) (w : I → ℕ) (q : ℕ) :
    ∃ j ≤ r, ∀ x ∈ S, w x ≤ 2^cut q r j ∨ 2^cut q r (j+1) < w x := by
  by_contra! bad
  have hit : ∀ j ∈ range (r+1), ∃ x, x ∈ S ∧
      2^cut q r j < w x ∧ w x ≤ 2^cut q r (j+1) :=
    fun j h => bad j (Nat.le_of_lt_succ (mem_range.mp h))
  have some := hit 0 (by simp)
  obtain ⟨x,_⟩ := some
  letI : Nonempty I := ⟨x⟩
  choose! f hf using hit
  have sep : ∀ a ∈ range (r+1), ∀ b ∈ range (r+1), a < b → f a ≠ f b := by
    intro a ha b hb lt e
    have small := (hf a ha).2.2
    have large := (hf b hb).2.1
    rw [e] at small
    exact Nat.not_lt_of_le (small.trans (Nat.pow_le_pow_right (by decide)
      (ordered q r (show a+1 ≤ b from lt)))) large
  have inj : Set.InjOn f ↑(range (r+1)) := by
    intro a ha b hb eq
    exact le_antisymm (le_of_not_gt (fun h => sep b hb a ha h eq.symm))
      (le_of_not_gt (fun h => sep a ha b hb h eq))
  have card := card_le_card_of_injOn f (fun j h => (hf j h).1) inj
  rw [card_range] at card
  omega

end Direct.Relay
