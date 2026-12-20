import Direct.FanCut

/-! The exact uniform average at a fresh query, by a two-point permutation. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

theorem blend (i : I) (b : Bool) (L R : Input I → ℚ)
    (hl : ∀ x, L (toggle i x) = L x)
    (hr : ∀ x, R (toggle i x) = R x) :
    2 * ∑ x, (1/2:ℚ)^(fee b (x i)) * (if x i then R x else L x) =
      (1/2:ℚ)^(fee b false) * ∑ x, L x +
      (1/2:ℚ)^(fee b true) * ∑ x, R x := by
  let F := fun x : Input I => (1/2:ℚ)^(fee b (x i)) * (if x i then R x else L x)
  let e : Input I ≃ Input I := ⟨toggle i,toggle i,twice i,twice i⟩
  have eq : ∑ x, F (toggle i x) = ∑ x, F x :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  change 2 * ∑ x, F x = _
  rw [two_mul]
  conv_lhs => rhs; rw [← eq]
  rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have bi : toggle i x i = !(x i) := Function.update_self ..
  cases a : x i <;> simp [F,a,bi,hl,hr,add_comm]

def scale (I : Type) [DecidableEq I] [Fintype I] (n : ℕ) :=
  (Fintype.card (Input I) : ℚ) * (3/4:ℚ)^n

theorem average (high : Input I) {t : DT I} (h : fresh t) (n : ℕ) :
    ∑ x, stake high x n t ≤ scale I n := by
  induction n generalizing t with
  | zero => simp [scale,stake]
  | succ n ih =>
    cases t with
    | leaf a =>
      simp only [stake,sum_const_zero]
      unfold scale
      positivity
    | ask i l r =>
      rw [fresh] at h
      have mix := blend i (high i) (fun x => stake high x n l)
        (fun x => stake high x n r)
        (fun x => independent i l h.1 high x n)
        (fun x => independent i r h.2.1 high x n)
      have cap := add_le_add
        (mul_le_mul_of_nonneg_left (ih h.2.2.1) (show 0 ≤ (1/2:ℚ)^fee (high i) false by positivity))
        (mul_le_mul_of_nonneg_left (ih h.2.2.2) (show 0 ≤ (1/2:ℚ)^fee (high i) true by positivity))
      have total : (1/2:ℚ)^fee (high i) false + (1/2:ℚ)^fee (high i) true = 3/2 := by
        cases high i <;> norm_num [fee]
      rw [← add_mul,total,← mix] at cap
      have rate : scale I (n+1) = scale I n * (3/4) := by
        unfold scale
        rw [pow_succ,mul_assoc]
      simp only [stake]
      rw [rate]
      linarith

end Direct.Fan
