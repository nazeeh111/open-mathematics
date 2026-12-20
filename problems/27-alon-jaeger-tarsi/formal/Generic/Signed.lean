import MatrixWeights.Wave
import Mathlib.Algebra.Field.ZMod

/-! # Translated identities at the signed letters -/

namespace AJT.Weights.Path
open Finset

variable {z : ℝ} (eq : C z 6 = C z 5)

include eq in
lemma signed_add (x t : ZMod 11) :
    wave z (x+t) + wave z (-x+t) = 2 * wave z x * wave z t := by
  rw [add_comm x, add_comm (-x),← sub_eq_add_neg]
  exact wave_add z (h:=5) rfl eq t x

include eq in
lemma odd_sum {A : Type} [Fintype A] (l : A → ZMod 11) (f : A → ℝ)
    (one : ∑ a, (wave z (l a-1) - wave z (l a+1))*f a = 0) (t : ZMod 11) :
    ∑ a, f a * (wave z (l a+t) - wave z (-l a+t)) = 0 := by
  let G (x : ZMod 11) := ∑ a, f a * (wave z (l a+x) - wave z (-l a+x))
  have recu (x : ZMod 11) : G (x+1)+G (x-1) = z*G x := by
    unfold G
    rw [← sum_add_distrib,mul_sum]
    apply Fintype.sum_congr
    intro a
    rw [← add_assoc,← add_assoc,← add_sub_assoc,← add_sub_assoc]
    linear_combination
      f a * wave_step z (h:=5) rfl eq (l a+x) - f a * wave_step z (h:=5) rfl eq (-l a+x)
  have aux (k : ℕ) : G k = 0 := by
    induction k using Nat.twoStepInduction with
    | zero => simp [G,wave_even]
    | one =>
      rw [Nat.cast_one]
      have h : G 1 = -(∑ a, (wave z (l a-1)-wave z (l a+1))*f a) := by
        rw [← sum_neg_distrib]
        unfold G
        apply Fintype.sum_congr
        intro a
        rw [show -l a+1 = -(l a-1) by ring,wave_even]
        ring
      rw [h,one,neg_zero]
    | more n a b =>
      have H := recu ((n+1 : ℕ) : ZMod 11)
      rw [← Nat.cast_succ, show ((n+1 : ℕ) : ZMod 11)-1 = (n : ZMod 11) by
        rw [Nat.cast_succ,add_sub_cancel_right],b,a,mul_zero,add_zero] at H
      exact H
  have h := aux t.val
  rw [ZMod.natCast_zmod_val] at h
  exact h

#print axioms odd_sum
end AJT.Weights.Path
