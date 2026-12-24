import Mathlib.Analysis.MeanInequalities

/-!
# Finite weighted inequalities for the local biclique estimate

The argument follows Sah, Sawhney, Stoner and Zhao, *A reverse Sidorenko
inequality*, Lemmas 3.1–3.2 (arXiv:1809.09462v3). We use the explicit
duality witness A^(p−1), without normalizing any of the measures.
-/

noncomputable section
open Finset
namespace Cubic.Local

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A weighted sum of three functions related by a pointwise
Cauchy–Schwarz bound satisfies the corresponding bound. -/
theorem sum_cs {m a b c : X → ℝ} (hm : ∀ i, 0 ≤ m i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, a i ^ 2 ≤ b i * c i) :
    (∑ i, m i * a i) ^ 2 ≤ (∑ i, m i * b i) * (∑ i, m i * c i) := by
  have hmb (i) := mul_nonneg (hm i) (hb i)
  have hmc (i) := mul_nonneg (hm i) (hc i)
  calc
    _ ≤ (∑ i, Real.sqrt ((m i * b i) * (m i * c i))) ^ 2 := by
      refine pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (hm i) (ha i))
        (sum_le_sum fun i _ => Real.le_sqrt_of_sq_le ?_) _
      rw [mul_pow, mul_mul_mul_comm (m i) (b i), ← sq]
      exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
    _ ≤ _ := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun i _ => hmb i)
      (fun i _ => hmc i) (fun i _ => Real.sq_sqrt (mul_nonneg (hmb i) (hmc i)))

private theorem dual_holder {p : ℝ} (hp : 1 ≤ p) {w a b : X → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, w i * a i ^ (p - 1) * b i ≤
      (∑ i, w i * a i ^ p) ^ (1 - p⁻¹) * (∑ i, w i * b i ^ p) ^ p⁻¹ := by
  rcases hp.eq_or_lt with h | hp
  · subst p
    simp
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let f (i : X) := w i ^ q⁻¹ * a i ^ (p - 1)
  let g (i : X) := w i ^ p⁻¹ * b i
  have hf (i) : 0 ≤ f i :=
    mul_nonneg (Real.rpow_nonneg (hw i) _) (Real.rpow_nonneg (ha i) _)
  have hg (i) : 0 ≤ g i := mul_nonneg (Real.rpow_nonneg (hw i) _) (hb i)
  have hfq (i) : f i ^ q = w i * a i ^ p := by
    dsimp only [f]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _)
      (Real.rpow_nonneg (ha i) _), Real.rpow_inv_rpow (hw i) hpq.symm.ne_zero,
      ← Real.rpow_mul (ha i), hpq.sub_one_mul_conj]
  have hgp (i) : g i ^ p = w i * b i ^ p := by
    dsimp only [g]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) (hb i),
      Real.rpow_inv_rpow (hw i) hpq.ne_zero]
  calc
    _ = ∑ i, f i * g i := by
      refine sum_congr rfl fun i _ => ?_
      dsimp only [f, g]
      rw [mul_mul_mul_comm (w i ^ q⁻¹), ← Real.rpow_of_add_eq (hw i)
        one_ne_zero hpq.symm.inv_add_inv_eq_one, Real.rpow_one, mul_assoc]
    _ ≤ _ := by
      simpa only [hfq, hgp, one_div, hpq.one_sub_inv] using
        Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq.symm
          (fun i _ => hf i) (fun i _ => hg i)

private theorem cancel_dual {p A B C : ℝ} (hp : 0 < p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : A ≤ B * (A ^ (1 - p⁻¹) * C ^ p⁻¹)) : A ≤ B ^ p * C := by
  rcases hA.eq_or_lt with he | ha
  · rw [← he]
    exact mul_nonneg (Real.rpow_nonneg hB _) hC
  have h' : A ^ p⁻¹ ≤ B * C ^ p⁻¹ := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos ha (1 - p⁻¹))
    rw [← Real.rpow_add ha, show p⁻¹ + (1 - p⁻¹) = 1 by ring, Real.rpow_one]
    exact h.trans_eq (by ac_rfl)
  have h'' := Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) h' hp.le
  rwa [Real.rpow_inv_rpow ha.le hp.ne', Real.mul_rpow hB (Real.rpow_nonneg hC _),
    Real.rpow_inv_rpow hC hp.ne'] at h''

private theorem sum_square (u : X → ℝ) :
    (∑ x, u x) ^ 2 = ∑ i : X × X, u i.1 * u i.2 := by
  rw [sq, Fintype.sum_mul_sum, Fintype.sum_prod_type]

/-- Cauchy–Schwarz with an outer Lᵖ norm, for every real p ≥ 1. -/
theorem mixed_cs {p : ℝ} (hp : 1 ≤ p)
    {m : X → ℝ} {w g : Y → ℝ} {h : X → Y → ℝ}
    (hm : ∀ x, 0 ≤ m x) (hw : ∀ y, 0 ≤ w y)
    (hg : ∀ y, 0 ≤ g y) (hh : ∀ x y, 0 ≤ h x y) :
    (∑ x, m x * (∑ y, w y * h x y * g y) ^ p) ^ 2 ≤
      (∑ y, w y * g y ^ 2) ^ p *
      ∑ x, m x * ∑ z, m z * (∑ y, w y * h x y * h z y) ^ p := by
  let A x := ∑ y, w y * h x y * g y
  let D y := ∑ x, m x * A x ^ (p - 1) * h x y
  let u (i : X × X) := m i.1 * m i.2
  let a (i : X × X) := A i.1 * A i.2
  let b (i : X × X) := ∑ y, w y * h i.1 y * h i.2 y
  have hA x : 0 ≤ A x := sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hw y) (hh x y)) (hg y)
  have hu i : 0 ≤ u i := mul_nonneg (hm _) (hm _)
  have ha i : 0 ≤ a i := mul_nonneg (hA _) (hA _)
  have hb i : 0 ≤ b i := sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hw y) (hh _ y)) (hh _ y)
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hdual : (∑ x, m x * A x ^ p) = ∑ y, w y * g y * D y := by
    simp only [D, mul_sum]
    rw [sum_comm (f := fun y x => w y * g y * (m x * A x ^ (p - 1) * h x y))]
    refine sum_congr rfl fun x _ => ?_
    have hpow : A x ^ p = A x ^ (p - 1) * A x := by
      simpa only [Real.rpow_one] using Real.rpow_of_add_eq (hA x)
        hp'.ne' (sub_add_cancel p 1)
    rw [hpow, ← mul_assoc]
    change m x * A x ^ (p - 1) * (∑ y, w y * h x y * g y) = _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ac_rfl
  have hD : ∑ y, w y * D y ^ 2 = ∑ i, u i * a i ^ (p - 1) * b i := by
    simp only [b, D, sum_square, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
    dsimp only [u, a]
    rw [Real.mul_rpow (hA i.1) (hA i.2)]
    ac_rfl
  have hL : (∑ i, u i * a i ^ p) = (∑ x, m x * A x ^ p) ^ 2 := by
    rw [sum_square]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [u, a]
    rw [Real.mul_rpow (hA i.1) (hA i.2), mul_mul_mul_comm]
  have hR : (∑ i, u i * b i ^ p) =
      ∑ x, m x * ∑ z, m z * (∑ y, w y * h x y * h z y) ^ p := by
    rw [Fintype.sum_prod_type]
    simp only [u, b, mul_sum, mul_assoc]
  rw [← hR]
  have hB : 0 ≤ ∑ y, w y * g y ^ 2 :=
    sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _)
  apply cancel_dual hp' (sq_nonneg _) hB
    (sum_nonneg fun i _ => mul_nonneg (hu i) (Real.rpow_nonneg (hb i) _))
  calc
    _ = (∑ y, w y * g y * D y) ^ 2 := congrArg (· ^ 2) hdual
    _ ≤ (∑ y, w y * g y ^ 2) * ∑ y, w y * D y ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
        (fun y _ => mul_nonneg (hw y) (sq_nonneg _))
        (fun y _ => mul_nonneg (hw y) (sq_nonneg _)) (fun y _ => by ring)
    _ ≤ _ := by
      rw [hD]
      have hh' := dual_holder hp hu ha hb
      rw [hL] at hh'
      exact mul_le_mul_of_nonneg_left hh' hB

end Cubic.Local
