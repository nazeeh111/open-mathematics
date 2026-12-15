import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An entrywise bound from the errors in the marginal sums.
For two positive scalings, the signed difference factors as
a nonnegative matrix times a row potential minus a column potential.
-/
namespace Adam.ScaleCut
noncomputable section
open Finset

private def step (t z : ℝ) : ℝ := if t < z then 1 else 0

private lemma step_mul (x y t c : ℝ) (hc : 0 ≤ c) :
    0 ≤ (step t x - step t y) * (c * (x-y)) := by
  by_cases hx : t < x <;> by_cases hy : t < y
  · simp [step, hx, hy]
  · have h := mul_nonneg hc (sub_nonneg.mpr ((not_lt.mp hy).trans hx.le))
    simpa [step, hx, hy] using h
  · have h := mul_nonpos_of_nonneg_of_nonpos hc
      (sub_nonpos.mpr ((not_lt.mp hx).trans hy.le))
    simpa [step, hx, hy] using h
  · simp [step, hx, hy]

private lemma step_exact (x y c : ℝ) (hc : 0 ≤ c) :
    |c * (x-y)| = (step (min x y) x - step (min x y) y) * (c * (x-y)) := by
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr h.le))]
    simp [step, min_eq_left h.le, h]
  · simp [h]
  · rw [abs_of_nonneg (mul_nonneg hc (sub_nonneg.mpr h.le))]
    simp [step, min_eq_right h.le, h]

theorem margin_bound {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (C D : ι → κ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hc : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i j, D i j = C i j * (u i - v j))
    (hr : ∀ i, |∑ j, D i j| ≤ ε) (hs : ∀ j, |∑ i, D i j| ≤ ε)
    (a : ι) (b : κ) :
    |D a b| ≤ ((Fintype.card ι : ℝ) + Fintype.card κ) * ε := by
  classical
  let t := min (u a) (v b)
  let E (i : ι) (j : κ) := (step t (u i) - step t (v j)) * D i j
  have nn (i : ι) (j : κ) : 0 ≤ E i j := by
    simp only [E, hd i j]
    exact step_mul _ _ _ _ (hc i j)
  have h0 : |D a b| = E a b := by
    simp only [E, hd a b]
    exact step_exact _ _ _ (hc a b)
  have h1 : E a b ≤ ∑ i, ∑ j, E i j := by
    have h2 := single_le_sum (f := E a) (fun j _ => nn a j) (mem_univ b)
    exact h2.trans (single_le_sum (f := fun i => ∑ j, E i j)
      (fun i _ => sum_nonneg (fun j _ => nn i j)) (mem_univ a))
  have decomp : (∑ i, ∑ j, E i j) =
      (∑ i, step t (u i) * ∑ j, D i j) - ∑ j, step t (v j) * ∑ i, D i j := by
    simp only [E, sub_mul, sum_sub_distrib, mul_sum]
    rw [sum_comm (f := fun i j => step t (v j) * D i j)]
  have r : (∑ i, step t (u i) * ∑ j, D i j) ≤ (Fintype.card ι : ℝ) * ε := by
    have bound (i : ι) (_ : i ∈ (@univ ι _)) : step t (u i) * (∑ j, D i j) ≤ ε := by
      by_cases h : t < u i
      · simpa [step,h] using (abs_le.mp (hr i)).2
      · simpa [step,h] using hε
    simpa using sum_le_sum bound
  have s : (Fintype.card κ : ℝ) * (-ε) ≤ ∑ j, step t (v j) * ∑ i, D i j := by
    have bound (j : κ) (_ : j ∈ (@univ κ _)) : -ε ≤ step t (v j) * (∑ i, D i j) := by
      by_cases h : t < v j
      · simpa [step,h] using (abs_le.mp (hs j)).1
      · simpa [step,h] using hε
    simpa using sum_le_sum bound
  rw [h0]
  refine h1.trans ?_
  rw [decomp]
  linarith only [r,s]

theorem scaling_bound {ι κ : Type} [Fintype ι] [Fintype κ]
    (W : ι → κ → ℝ) (A a : ι → ℝ) (B b : κ → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hw : ∀ i j, 0 ≤ W i j) (ha : ∀ i, 0 < a i) (hB : ∀ j, 0 < B j)
    (hr : ∀ i, |∑ j, (W i j * (A i * B j) - W i j * (a i * b j))| ≤ ε)
    (hs : ∀ j, |∑ i, (W i j * (A i * B j) - W i j * (a i * b j))| ≤ ε)
    (i : ι) (j : κ) :
    |W i j * (A i * B j) - W i j * (a i * b j)| ≤
      ((Fintype.card ι : ℝ) + Fintype.card κ) * ε := by
  apply margin_bound (fun u => A u / a u) (fun v => b v / B v)
    (fun u v => W u v * a u * B v)
    (fun u v => W u v * (A u * B v) - W u v * (a u * b v))
    ε hε (fun u v => mul_nonneg (mul_nonneg (hw u v) (ha u).le) (hB v).le) _ hr hs
  intro u v
  rw [mul_sub]
  have h1 : W u v * a u * B v * (A u / a u) = W u v * (A u * B v) := by
    calc
      _ = W u v * ((A u / a u) * a u * B v) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (ha u).ne']
  rw [h1, mul_assoc (W u v * a u), mul_div_cancel₀ _ (hB v).ne']
  ring

end
end Adam.ScaleCut
