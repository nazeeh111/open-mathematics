import MatrixWeights.Root
import Weights
import Mathlib.Tactic.LinearCombination

/-!
# A real test function on the odd cyclic group
-/
open Finset
noncomputable section
namespace AJT.Weights
variable {p h : ℕ} [NeZero p] (z : ℝ)

def dist0 (a : ZMod p) := min a.val (p - a.val)
def wave (a : ZMod p) : ℝ := C z (dist0 a) / 2

lemma wave_even (x : ZMod p) : wave z (-x) = wave z x := by
  by_cases hx : x = 0
  · simp [hx]
  haveI : NeZero x := ⟨hx⟩
  unfold wave dist0
  rw [ZMod.val_neg_of_ne_zero, Nat.sub_sub_self (ZMod.val_lt x).le, min_comm]

omit [NeZero p] in
@[simp] lemma wave_zero : wave z (0 : ZMod p) = 1 := by
  norm_num [wave,dist0]

variable (odd : p = 2*h+1) (rootEq : C z (h+1) = C z h)
include odd in
lemma half_nat (x : ZMod p) : ∃ a : ℕ, a ≤ h ∧ (x = a ∨ x = -(a : ZMod p)) := by
  have xl := ZMod.val_lt x
  by_cases hx : x.val ≤ h
  · exact ⟨x.val,hx,Or.inl (ZMod.natCast_zmod_val x).symm⟩
  refine ⟨p-x.val,by omega,Or.inr ?_⟩
  rw [Nat.cast_sub xl.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

omit [NeZero p] in
include odd in
lemma wave_small (a : ℕ) (ha : a ≤ h) :
    wave z (a : ZMod p) = C z a / 2 := by
  unfold wave dist0
  rw [ZMod.val_natCast_of_lt (by omega : a < p),min_eq_left (by omega : a ≤ p-a)]

include odd rootEq in
lemma wave_next (a : ℕ) (ha : a ≤ h+1) :
    wave z (a : ZMod p) = C z a / 2 := by
  rcases Nat.eq_or_lt_of_le ha with e | e
  · subst a
    have eq : ((↑(h+1) : ZMod p)) = -(h : ZMod p) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show h+1+h=p by omega, ZMod.natCast_self]
    rw [eq,wave_even,wave_small z odd _ le_rfl,rootEq]
  exact wave_small z odd a (Nat.le_of_lt_succ e)

include odd rootEq in
lemma wave_step (x : ZMod p) :
    wave z (x+1) + wave z (x-1) = z * wave z x := by
  have nat (a : ℕ) (ha : a ≤ h) : wave z ((a : ZMod p)+1) + wave z ((a : ZMod p)-1) =
      z * wave z (a : ZMod p) := by
    cases a with
    | zero =>
      rw [Nat.cast_zero,zero_add,zero_sub,wave_even,wave_zero]
      have one : wave z (1 : ZMod p) = z/2 := by
        simpa only [Nat.cast_one,C_one] using wave_next z odd rootEq 1 (by omega)
      rw [one]
      ring
    | succ k =>
      rw [← Nat.cast_succ, Nat.cast_succ (n := k), add_sub_cancel_right,
        ← Nat.cast_succ, wave_next z odd rootEq _ (by omega), wave_small z odd _ (by omega),
        wave_small z odd _ ha,step]
      ring
  obtain ⟨a,ha,hx|hx⟩ := half_nat odd x
  · exact hx.symm ▸ nat a ha
  rw [hx,show -(a : ZMod p)+1 = -(a-1) by ring,
    show -(a : ZMod p)-1 = -(a+1) by ring,wave_even,wave_even,wave_even,add_comm]
  exact nat a ha

include odd rootEq in
lemma wave_add_nat (x : ZMod p) (k : ℕ) :
    wave z (x+(k : ZMod p)) + wave z (x-(k : ZMod p)) = C z k * wave z x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [two_mul]
  | one => simpa using wave_step z odd rootEq x
  | more k a b =>
    have e := wave_step z odd rootEq (x+((k+1 : ℕ) : ZMod p))
    have f := wave_step z odd rootEq (x-((k+1 : ℕ) : ZMod p))
    rw [add_assoc, ← Nat.cast_succ,
      show x + ((k+1 : ℕ) : ZMod p) - 1 = x + (k : ZMod p) by rw [Nat.cast_succ]; ring] at e
    rw [show x - ((k+1 : ℕ) : ZMod p) - 1 = x - ((k+2 : ℕ) : ZMod p) by rw [Nat.cast_succ (n := k+1)]; ring,
      show x - ((k+1 : ℕ) : ZMod p) + 1 = x - (k : ZMod p) by rw [Nat.cast_succ]; ring] at f
    rw [step]
    linear_combination e + f - a + z * b

include odd rootEq in
lemma wave_add (x y : ZMod p) :
    wave z (x+y) + wave z (x-y) = 2 * wave z y * wave z x := by
  obtain ⟨a,ha,hy|hy⟩ := half_nat odd y
  · rw [hy, wave_add_nat z odd rootEq x a,wave_small z odd a ha]
    ring
  rw [hy, ← sub_eq_add_neg, sub_neg_eq_add, add_comm, wave_add_nat z odd rootEq x a,
    wave_even,wave_small z odd a ha]
  ring

include odd rootEq in
lemma wave_mean (ne : z ≠ 2) : (∑ x : ZMod p, wave z x) = 0 := by
  have e := Fintype.sum_congr _ _ (wave_step z odd rootEq)
  have a := Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (wave z)
  have b := Equiv.sum_comp (Equiv.addRight (-1 : ZMod p)) (wave z)
  change (∑ x, wave z (x+1)) = _ at a
  change (∑ x, wave z (x + -1)) = _ at b
  rw [sum_add_distrib, a, ← mul_sum] at e
  simp_rw [sub_eq_add_neg] at e
  rw [b] at e
  apply (mul_eq_zero.mp (show (z-2)*(∑ x : ZMod p, wave z x) = 0 by
    rw [sub_mul, ← e, two_mul,sub_self])).resolve_left (sub_ne_zero.mpr ne)

end AJT.Weights
