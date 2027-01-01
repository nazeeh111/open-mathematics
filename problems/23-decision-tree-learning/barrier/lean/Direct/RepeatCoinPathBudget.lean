import Direct.RepeatCoinPathFair

/-!
# Paying for statistical skips from the stage budget

The bound on the sum of the excess confidence parameters is an input
from the sampling argument. Counting all original internal vertices and
selecting the billed ones are both proved here. The final two bounds
apply to the recursive fair average of half the joint pivotal mass.
-/

open UniformBarrier Real
open scoped Classical
noncomputable section
namespace Direct.Repetition.CoinPath
open Cut Prune

variable {I : Type} {t : DT I} {D s : ℕ} {Q ρ N C : ℝ}
    {B Z : List Bool → ℝ}

theorem vertexSum_add (B Z : List Bool → ℝ) (d : ℕ) (t : DT I) (q : List Bool) :
    vertexSum (fun a => B a + Z a) d t q = vertexSum B d t q + vertexSum Z d t q := by
  induction d generalizing t q with
  | zero => simp [vertexSum]
  | succ d ih =>
    cases t with
    | leaf => simp [vertexSum]
    | ask i l r => simp only [vertexSum,ih]; ring

theorem vertexSum_const (hQ : 0 ≤ Q) (d : ℕ) (t : DT I) (q : List Bool) :
    vertexSum (fun _ => Q) d t q + Q ≤ t.leaves * Q := by
  have pos (u : DT I) : (1 : ℝ) ≤ u.leaves := by
    have n : 1 ≤ u.leaves := by
      induction u with
      | leaf => exact le_rfl
      | ask _ _ _ il _ => exact il.trans (Nat.le_add_right _ _)
    exact_mod_cast n
  induction d generalizing t q with
  | zero =>
    rw [vertexSum,zero_add]
    exact le_mul_of_one_le_left hQ (pos t)
  | succ d ih =>
    cases t with
    | leaf => simp [vertexSum,Tree.leaves]
    | ask i l r =>
      rw [vertexSum,Tree.leaves,Nat.cast_add]
      linarith only [ih l (q ++ [false]),ih r (q ++ [true])]

/-- On the event that the total excess is at most s, the confidence
budget summed over all internal vertices is at most twice s times Q. -/
theorem confidence_budget (size : t.leaves ≤ s) (hQ : 1 ≤ Q)
    (excess : vertexSum Z D t [] ≤ s) :
    vertexSum (fun q => Q + Z q) D t [] ≤ 2 * s * Q := by
  have h : 0 ≤ Q := zero_le_one.trans hQ
  have bound := vertexSum_const h D t []
  have small := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) h
  have large := le_mul_of_one_le_right (Nat.cast_nonneg s) hQ
  rw [vertexSum_add (fun _ => Q)]
  linarith only [bound,small,large,h,excess]

theorem budget_rate (budget : vertexSum B D t [] ≤ 2 * s * Q)
    (hN : 0 < N) (hC : 0 < C) (sample : C * s * Q ≤ N * ρ) :
    vertexSum B D t [] / N ≤ 2 * ρ / C := by
  rw [div_le_div_iff₀ hN hC]
  linarith only [mul_le_mul_of_nonneg_right budget hC.le,sample]

theorem root_budget {E A : ℝ} (hρ : 0 ≤ ρ) (hC : 0 < C) (hA : 0 ≤ A)
    (err : E ≤ 2 * ρ) (budget : A ≤ 2 * ρ / C) :
    √(4 * E * A) ≤ 4 * ρ / √C := by
  have sq : 4 * E * A ≤ (4 * ρ / √C)^2 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left err (by norm_num : (0 : ℝ) ≤ 4))
      budget hA (by positivity)).trans_eq ?_
    rw [div_pow,Real.sq_sqrt hC.le]
    ring
  exact (Real.sqrt_le_sqrt sq).trans_eq (Real.sqrt_sq (by positivity))

variable [DecidableEq I] [Fintype I] {p : Plan I}

/-- The extra joint cost at a statistical skip, before coin weighting. -/
def pivotCost (f : Input I → Bool) (e : Entry I) : ℝ :=
  (joint f e.face e.label : ℝ) / 2

/-- For a unate target the averaging cost includes a square-root term.
The statistical hypothesis is required only at billed skips. -/
theorem unate_fair_bound (f h : Input I → Bool) (hB : ∀ q, 0 ≤ B q)
    (budget : vertexSum B D t [] ≤ 2 * s * Q)
    (hN : 0 < N) (hC : 0 < C) (sample : C * s * Q ≤ N * ρ)
    (err : mass (errors f h) blank ≤ 2 * ρ)
    (stat : ∀ e ∈ billed D t p, (joint f e.face e.label : ℝ) ≤
      4 * radius (errors f h) B N e) :
    fairCost (pivotCost f) D t p [] blank 0 ≤ (24 / √C + 12 / C) * ρ := by
  have hρ : 0 ≤ ρ := by linarith only [err,mass_nonneg (errors f h) blank]
  have ba := budget_rate budget hN hC sample
  have sq := root_budget hρ hC (div_nonneg (vertexSum_nonneg hB _ _ _) hN.le) err ba
  rw [fairCost_eq]
  have first : charge (billed D t p) (pivotCost f) ≤
      charge (billed D t p) (fun e => 2 * radius (errors f h) B N e) := by
    apply charge_mono
    intro e he
    unfold pivotCost
    linarith only [stat e he]
  rw [charge_scale] at first
  refine (first.trans (unate_charge (List.Sublist.refl _) (errors f h) hB hN.le)).trans ?_
  calc
    _ ≤ 6 * (4 * ρ / √C) + 6 * (2 * ρ / C) := by linarith only [sq,ba]
    _ = _ := by ring

/-- For arbitrary targets the sharper joint estimate gives a purely
linear cost, with no assumption on a preceding hypothesis. -/
theorem arbitrary_fair_bound (f : Input I → Bool) (hB : ∀ q, 0 ≤ B q)
    (budget : vertexSum B D t [] ≤ 2 * s * Q)
    (hN : 0 < N) (hC : 0 < C) (sample : C * s * Q ≤ N * ρ)
    (stat : ∀ e ∈ billed D t p, (joint f e.face e.label : ℝ) ≤ 16 * (4 * rate B N e)) :
    fairCost (pivotCost f) D t p [] blank 0 ≤ (64 / C) * ρ := by
  rw [fairCost_eq]
  have first : charge (billed D t p) (pivotCost f) ≤
      charge (billed D t p) (fun e => 8 * (4 * rate B N e)) := by
    apply charge_mono
    intro e he
    unfold pivotCost
    linarith only [stat e he]
  rw [charge_scale] at first
  refine (first.trans (arbitrary_charge (List.Sublist.refl _) hB hN.le)).trans ?_
  calc
    _ ≤ 32 * (2 * ρ / C) :=
      mul_le_mul_of_nonneg_left (budget_rate budget hN hC sample) (by norm_num)
    _ = _ := by ring

end Direct.Repetition.CoinPath
