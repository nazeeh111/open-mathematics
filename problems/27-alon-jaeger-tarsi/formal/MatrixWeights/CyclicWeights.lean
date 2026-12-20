import MatrixWeights.Wave
import Mathlib.Algebra.Field.ZMod

/-!
# From integral cyclic convolution to the real translated cancellation identities
-/
namespace AJT.Weights
open Finset

def sumF {n : ℕ} (f : Fin n → ℤ) : ℤ :=
  (List.ofFn f).sum

lemma sumF_eq {n : ℕ} (f : Fin n → ℤ) : sumF f = ∑ k, f k := by
  unfold sumF
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,List.sum_cons,ih,Fin.sum_univ_succ]

def allF {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).all f
lemma allF_iff {n : ℕ} {f : Fin n → Bool} : allF f = true ↔ ∀ i, f i = true := by
  simp [allF]

variable {p h : ℕ} [NeZero p]
def sumZ (f : ZMod p → ℤ) : ℤ := sumF (fun i : Fin p => f (ZMod.finEquiv p i))
def allZ (f : ZMod p → Bool) : Bool := allF (fun i : Fin p => f (ZMod.finEquiv p i))

lemma sumZ_eq (f : ZMod p → ℤ) : sumZ f = ∑ k, f k := by
  rw [sumZ,sumF_eq]
  exact Equiv.sum_comp (ZMod.finEquiv p).toEquiv f

lemma allZ_iff {f : ZMod p → Bool} : allZ f = true ↔ ∀ i, f i = true := by
  rw [allZ,allF_iff]
  constructor
  · intro a x
    obtain ⟨i,rfl⟩ := (ZMod.finEquiv p).surjective x
    exact a i
  · exact fun h i => h _

noncomputable section

def realEval (z : ℝ) (r : ZMod p → ℤ) := ∑ k, (r k : ℝ) * wave z k

variable (z : ℝ) (odd : p = 2*h+1) (rootEq : C z (h+1) = C z h)

include odd rootEq in
lemma action (r : ZMod p → ℤ) (even : ∀ a, r (-a) = r a) (x : ZMod p) :
    realEval z r * wave z x = ∑ a, (r a : ℝ) * wave z (x+a) := by
  have s : (∑ a, (r a : ℝ) * wave z (x-a)) = ∑ a, (r a : ℝ) * wave z (x+a) := by
    have t := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun a => (r a : ℝ) * wave z (x+a))
    simpa only [Equiv.neg_apply, even, sub_eq_add_neg] using t
  have add : (∑ a, (r a : ℝ) * wave z (x+a)) + (∑ a, (r a : ℝ) * wave z (x-a)) =
      2 * (realEval z r * wave z x) := by
    simp only [realEval, ← sum_add_distrib, sum_mul, mul_sum]
    apply Fintype.sum_congr
    intro i
    rw [← mul_add, wave_add z odd rootEq]
    ring
  rw [s] at add
  linarith only [add]

include odd rootEq in
lemma convolution {I : Type} [Fintype I] (l : I → ZMod p) (u : I → ℤ)
    (r : I → ZMod p → ℤ) (even : ∀ i k, r i (-k) = r i k)
    (coef : ∀ k, ∑ i, u i * r i (k-l i) = 0) (t : ZMod p) :
    ∑ i, realEval z (r i) * (u i : ℝ) * wave z (l i+t) = 0 := by
  have aux (i : I) : realEval z (r i) * (u i : ℝ) * wave z (l i+t) =
      ∑ k, ((u i : ℝ) * (r i (k-l i) : ℝ)) * wave z (k+t) := by
    rw [mul_comm (realEval z _),mul_assoc,action z odd rootEq _ (even i),mul_sum]
    have a := Equiv.sum_comp (Equiv.addRight (l i))
      (fun k => ((u i : ℝ) * (r i (k-l i) : ℝ)) * wave z (k+t))
    rw [← a]
    apply Fintype.sum_congr
    intro k
    change (u i : ℝ) * (_ * wave z (l i+t+k)) =
      ((u i : ℝ) * (r i (k+l i-l i) : ℝ)) * wave z (k+l i+t)
    rw [add_sub_cancel_right,show l i+t+k = k+l i+t by ring,mul_assoc]
  simp_rw [aux]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  have h0 := congrArg (fun v : ℤ => (v : ℝ)) (coef k)
  push_cast at h0
  rw [← sum_mul,h0,zero_mul]

def lower (c e : ℕ → ℤ) (r : ZMod p → ℤ) : ℤ :=
  sumZ (fun k => r k * c (dist0 k) - |r k| * e (dist0 k))
def upper (c e : ℕ → ℤ) (r : ZMod p → ℤ) : ℤ :=
  sumZ (fun k => r k * c (dist0 k) + |r k| * e (dist0 k))

include odd in
lemma eval_bounds (c e : ℕ → ℤ) (q : ℤ) (r : ZMod p → ℤ)
    (approx : ∀ n, n ≤ h → |(q : ℝ) * C z n - c n| ≤ e n) :
    (lower c e r : ℝ) ≤ (2*q)*realEval z r ∧
    (2*q : ℝ)*realEval z r ≤ upper c e r := by
  unfold lower upper realEval
  rw [sumZ_eq,sumZ_eq,mul_sum]
  push_cast
  have aux (k : ZMod p) :
      (r k : ℝ) * c (dist0 k) - |(r k : ℝ)| * e (dist0 k) ≤
          2*q*((r k : ℝ)*wave z k) ∧
      2*q*((r k : ℝ)*wave z k) ≤
          (r k : ℝ)*c (dist0 k) + |(r k : ℝ)| * e (dist0 k) := by
    have he := mul_le_mul_of_nonneg_left (approx (dist0 k) (by
      unfold dist0
      have kl := ZMod.val_lt k
      omega)) (abs_nonneg (r k : ℝ))
    rw [← abs_mul,abs_le] at he
    unfold wave
    constructor <;> linarith only [he.1,he.2]
  exact ⟨sum_le_sum fun k _ => (aux k).1,sum_le_sum fun k _ => (aux k).2⟩

end
end AJT.Weights
