import DenseCuts
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
Finite estimates for transfers between nested sets of arcs.
The last statement uses the path and cycle counts of PathBridge.
It derives the reversal from two explicit counting inequalities and the
endpoint bounds. The lists and their inverse counts are treated in the paper.
-/
open OMA.S_opg_adams_conjecture OMA.AdamBridge

namespace Adam.Dense
open Finset
noncomputable section

/-- Rank restrictions on all backward spans, local clipping and the
far-pivot estimate with all distances divided by the chosen span. -/
theorem local_span (l r : ℝ) (h : l ≤ 1 + (r+l)/4) :
    (r ≤ 13 → l ≤ 17/3) ∧ (13 < r → l < r - 7) ∧
    (32 < r → l < r - 19) ∧ (r ≤ 4 → r+l ≤ 7) := by
  constructor
  · intro h₁; linarith
  constructor
  · intro h₁; linarith
  constructor
  · intro h₁; linarith
  · intro h₁; linarith

/-- If a whole interval of marks is covered by the old arc,
the indicated neighbor step still covers the inset interval. -/
theorem shorten_step (l a b r u v h : ℝ) (hh : 0 ≤ h) (ha : l ≤ a) (hb : b ≤ r)
    (hn : ¬ (l+h ≤ u ∧ v ≤ r-h)) :
    (u ≤ a+h ∧ b-h ≤ r) ∨ (l ≤ a+h ∧ b-h ≤ v) := by
  by_cases h₁ : l+h ≤ u
  · right
    have h₂ : ¬ (v ≤ r-h) := fun hv => hn ⟨h₁, hv⟩
    constructor <;> linarith
  · left
    constructor <;> linarith

/-- Exponential lower bound on the mass of the nonempty subsets. -/
theorem interval_subsets (k d : ℝ) (N : ℕ)
    (hk : 1 ≤ k) (hn : d ≤ 7*N) :
    Real.exp (d/(77*k)) - 1 ≤ (1 + 1/(2*(1+4*k)))^N - 1 := by
  have kp : 0 < k := by linarith
  let z := 1 + 1/(2*(1+4*k))
  have zp : 0 < z := by unfold z; positivity
  have hlow := Real.log_le_sub_one_of_pos (inv_pos.mpr zp)
  rw [Real.log_inv] at hlow
  have hb : 1/(11*k) ≤ Real.log z := by
    have low : 1/(11*k) ≤ 1 - z⁻¹ := by
      rw [le_sub_comm, inv_eq_one_div]
      unfold z
      field_simp
      nlinarith
    linarith
  have hb' : d/(77*k) ≤ N * Real.log z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N))
    field_simp
    linarith
  have h := Real.exp_le_exp_of_le hb'
  rw [Real.exp_nat_mul, Real.exp_log zp] at h
  exact sub_le_sub_right h _

/-- Single transfer after clearing the two inverse-count denominators. -/
theorem shrink_load (L U G B r : ℝ)
    (hL : 0 ≤ L) (hG : G * 4 ≤ L) (hQ : L ≤ G+B)
    (hB : (Real.exp (2*r)-1)*B ≤ 2*U) (hr : 4 ≤ r) :
    Real.exp r * L ≤ U := by
  have he : 5 ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hm : 8 * Real.exp r ≤ 3*(Real.exp (2*r)-1) := by
    rw [two_mul, Real.exp_add]
    nlinarith
  have hd : 0 ≤ Real.exp (2*r) - 1 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hm hL
  have h₂ := mul_le_mul_of_nonneg_left (show 3*L ≤ 4*B by linarith) hd
  linarith

/-- Iteration of the loss bounds from the outer to the inner intervals. -/
theorem nested_load (L : ℕ → ℝ) (M : ℕ) (r : ℝ)
    (hs : ∀ j < M, Real.exp r * L j ≤ L (j+1)) :
    Real.exp (M*r) * L 0 ≤ L M := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hh := mul_le_mul_of_nonneg_left
      (ih (fun j hj => hs j (by omega))) (Real.exp_pos r).le
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, Real.exp_add, mul_assoc]
    exact le_trans hh (hs m (by omega))

theorem interval_exponent (d k : ℝ) (n M : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hd : 768*k ≤ d)
    (ht : 768^2*k^2*Real.log n ≤ d^2)
    (hm : d ≤ 576*k*M) :
    (n : ℝ)^6 ≤ Real.exp (M*(d/(154*k))) := by
  have hp : 0 < d := by linarith
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hx : 6 * Real.log n ≤ M * (d/(154*k)) := by
    have h₁ := mul_le_mul_of_nonneg_right hm hp.le
    have h₂ := mul_nonneg (sq_nonneg k) hl
    apply le_of_mul_le_mul_left _ hk
    field_simp
    nlinarith
  have h := Real.exp_le_exp_of_le hx
  have hr : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
  rw [hr, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn)] at h
  exact h

def intervalLoss {n : ℕ} (T : Fin n → Fin n → Prop)
    (S : Finset (Fin n × Fin n)) : ℝ :=
  ∑ e ∈ S, (pathCount T e.2 e.1 : ℝ)

def intervalInputs {n : ℕ} (T : Fin n → Fin n → Prop)
    (S : Finset (Fin n × Fin n)) : ℝ :=
  ∑ e ∈ S, (pathCount T e.1 e.2 : ℝ)

/-- A finite certificate for strictly reducing the original cycle count.
The numerical bounds are on concrete counts of simple paths. -/
theorem interval_descent {n : ℕ} (T : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ T i i) (ht : ∀ i j, i ≠ j → (T i j ↔ ¬ T j i))
    (N : ℕ) (hn : 3 ≤ N) (F : ℕ → Finset (Fin n × Fin n))
    (G B : ℕ → ℝ) (M : ℕ) (r : ℝ)
    (ha : ∀ i ≤ M, F i ⊆ F M) (hT : F M ⊆ arcSet T)
    (hnr : 4 ≤ r) (hscale : (N : ℝ)^6 ≤ Real.exp (M*r))
    (hg : ∀ j < M, 4*G j ≤ intervalLoss T (F j))
    (hb : ∀ j < M, (Real.exp (2*r)-1)*B j ≤ 2 * intervalLoss T (F (j+1)))
    (hs : ∀ j < M, intervalInputs T (F j) ≤ G j + B j)
    (h₀ : 0 < intervalLoss T (F 0))
    (hend : intervalLoss T (F M) ≤ 2 * (N : ℝ)^5 * intervalLoss T (F 0)) :
    ∃ e ∈ F M, (cycles (reverse T e.1 e.2)).ncard < (cycles T).ncard := by
  by_contra! bad
  let L := fun i => intervalLoss T (F i)
  have step (j : ℕ) (hj : j < M) : Real.exp r * L j ≤ L (j+1) := by
    have hlj : L j ≤ intervalInputs T (F j) := by
      apply sum_le_sum
      intro e he
      have hr := margin_eq hirr ht e (hT (ha j hj.le he))
      have hi : ((cycles T).ncard : ℝ) ≤ (cycles (reverse T e.1 e.2)).ncard := by
        exact_mod_cast bad e (ha j hj.le he)
      unfold margin at hr
      linarith
    apply shrink_load (L j) (L (j+1)) (G j) (B j) r
    · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    · rw [mul_comm]
      exact hg j hj
    · exact hlj.trans (hs j hj)
    · exact hb j hj
    · exact hnr
  have h₁ := nested_load L M r step
  have h₂ := mul_le_mul_of_nonneg_right hscale h₀.le
  have h₃ : 2*(N : ℝ)^5 < (N : ℝ)^6 := by
    have hp : (2 : ℝ) < N := by exact_mod_cast hn
    rw [pow_succ, mul_comm 2]
    exact mul_lt_mul_of_pos_left hp (by positivity)
  exact (not_le.mpr (mul_lt_mul_of_pos_right h₃ h₀)) (h₂.trans (h₁.trans hend))

end
end Adam.Dense
