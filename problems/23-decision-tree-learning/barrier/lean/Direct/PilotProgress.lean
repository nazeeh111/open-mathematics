import Direct.PilotMean

/-! Strict inward movement of either endpoint drops the width. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

namespace Profiles
variable {I : Type} [DecidableEq I] [Fintype I]
   {l u f g : (I → Bool) → Bool} {a b c d : ℕ}

def level (f : (I → Bool) → Bool) (a : ℕ) :=
  4*count f = Fintype.card (I → Bool)*a

theorem rising (bnd : ∀ x, f x ≤ g x) (s : level f a) (t : level g b) :
    a ≤ b ∧ (a = b → f = g) := by
  unfold level at s t
  by_cases e : f = g
  · subst g
    have m : 0 < Fintype.card (I → Bool) := Fintype.card_pos
    have eq := Nat.eq_of_mul_eq_mul_left m (s.symm.trans t)
    exact ⟨eq.le, fun _ => rfl⟩
  have h := Nat.mul_lt_mul_of_pos_left (strict bnd e) (by decide : 0 < 4)
  rw [s,t] at h
  have lt : a < b := lt_of_not_ge fun p => Nat.not_le_of_lt h (Nat.mul_le_mul_left _ p)
  exact ⟨lt.le, fun q => (lt.ne q).elim⟩

theorem shrink (lo : ∀ x, l x ≤ f x) (hi : ∀ x, g x ≤ u x)
    (ok : ∀ x, f x ≤ g x) (change : l ≠ f ∨ u ≠ g)
    (s : level l a) (t : level f b) (v : level g c) (w : level u d) :
    c-b < d-a := by
  obtain ⟨ab,h⟩ := rising lo s t
  obtain ⟨cd,p⟩ := rising hi v w
  have bc := (rising ok t v).1
  rcases change with e | e
  · have k : a ≠ b := fun q => e (h q)
    omega
  have k : c ≠ d := fun q => e (p q).symm
  omega
end Profiles

end Direct.Pilot
