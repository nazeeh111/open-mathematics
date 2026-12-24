import Cubic.Estimates
import Cubic.Affinity

/-!
A refinement of Hölder at two designated indices. The first uses
a third moment, the second a sixth. Redistribution measures the
affinity of the two corresponding probability densities.
-/
noncomputable section
namespace Cubic.Stability
open Finset
variable {I S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

/-- Divide a designated factor by its old fee. -/
structure Ratio (f : S → ℝ) (p c : ℝ) (n : ℕ) (b : S → ℝ) : Prop where
  weight : p = 1 / (n : ℝ)
  pos : 0 < c
  eq : ∀ y, (f y / c) ^ n = b y

private theorem redistribute (hr : ProductRule I S)
    {t : Finset I} {f : I → S → ℝ} {p c : I → ℝ}
    (hm : ∀ x, 0 ≤ μ x) (hf : ∀ k ∈ t, Estimate μ (f k) (p k) (c k))
    (hs : ∑ k ∈ t, p k = 1)
    {i j : I} (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j)
    {g l : S → ℝ} {d : ℝ} (hg : Estimate μ g (p i) (d * c i))
    (hl : Estimate μ l (p j) (c j))
    (he : ∀ x, g x * l x = f i x * f j x) :
    (∑ x, μ x * ∏ k ∈ t, f k x) ≤ d * ∏ k ∈ t, c k := by
  classical
  let F (k : I) := if k = i then g else if k = j then l else f k
  let C (k : I) := if k = i then d * c k else c k
  have hnew (k : I) (hk : k ∈ t) : Estimate μ (F k) (p k) (C k) := by
    by_cases ha : k = i
    · subst k; simpa only [F,C,if_true] using hg
    by_cases hb : k = j
    · subst k; simpa only [F,C,ha,if_false,if_true] using hl
    simpa only [F,C,ha,hb,if_false] using hf k hk
  have hj' := mem_erase.mpr ⟨hne.symm,hj⟩
  have split (φ : I → ℝ) :
      (∏ k ∈ t, φ k) = φ i * φ j * ∏ k ∈ (t.erase i).erase j, φ k := by
    rw [← mul_prod_erase _ φ hi, ← mul_prod_erase _ φ hj',mul_assoc]
  have hfc (x : S) : (∏ k ∈ t, f k x) = ∏ k ∈ t, F k x := by
    rw [split (fun k => f k x),split (fun k => F k x)]
    have h' : F i x * F j x = f i x * f j x := by simpa [F,hne.symm] using he x
    rw [h']
    apply congrArg (f i x * f j x * ·)
    apply prod_congr rfl
    intro k hk
    obtain ⟨b,hk⟩ := mem_erase.mp hk
    simp [F,(mem_erase.mp hk).1,b]
  have hcc : (∏ k ∈ t, C k) = d * ∏ k ∈ t, c k := by
    rw [← mul_prod_erase _ C hi,← mul_prod_erase _ c hi,← mul_assoc]
    have h' : C i = d * c i := by simp [C]
    rw [h']
    exact congrArg (_ * ·) (prod_congr rfl fun k hk => if_neg (mem_erase.mp hk).1)
  simp_rw [hfc]
  exact (hr t μ F p C hm hnew hs).trans_eq hcc

private theorem regroup {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a * b) ^ 3 = Real.sqrt (a ^ 3 * b ^ 6) := by
  rw [← Real.sqrt_sq (pow_nonneg (mul_nonneg (Real.sqrt_nonneg a) hb) 3)]
  congr 1
  rw [mul_pow, mul_pow, pow_right_comm (Real.sqrt a) 3 2, Real.sq_sqrt ha, ← pow_mul]

theorem affinity_holder (h : Normal W μ) (hr : ProductRule I S)
    {t : Finset I} {f : I → S → ℝ} {p c : I → ℝ}
    (hf : ∀ k ∈ t, Estimate μ (f k) (p k) (c k))
    (hs : ∑ k ∈ t, p k = 1) {x : S} (hx : 0 < μ x)
    {i j : I} (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j)
    (hu : Ratio (f i) (p i) (c i) 3 (conditional W μ x))
    (hv : Ratio (f j) (p j) (c j) 6 (marginal W μ)) :
    (∑ y, μ y * ∏ k ∈ t, f k y) ≤ gain W μ x * ∏ k ∈ t, c k := by
  let a (y : S) := f i y / c i
  let b (y : S) := f j y / c j
  have ha (y : S) : 0 ≤ a y := div_nonneg ((hf _ hi).nn y) hu.pos.le
  have hb (y : S) : 0 ≤ b y := div_nonneg ((hf _ hj).nn y) hv.pos.le
  let g (y : S) := c i * (Real.sqrt (a y) * b y)
  let l (y : S) := c j * Real.sqrt (a y)
  refine redistribute hr h.mass hf hs hi hj hne (g := g) (l := l) ?_ ?_ ?_
  · refine ⟨fun y => mul_nonneg hu.pos.le (mul_nonneg (Real.sqrt_nonneg _) (hb y)),
      mul_nonneg (gain_nonneg h x) hu.pos.le, Or.inr ⟨3, by decide, hu.weight, ?_⟩⟩
    rw [mul_pow, gain_cube h, affinity, sum_mul]
    apply le_of_eq
    refine sum_congr rfl fun y _ => ?_
    have hreg := regroup (ha y) (hb y)
    rw [← hu.eq, ← hv.eq]
    change μ y * (c i * (Real.sqrt (a y) * b y)) ^ 3 =
      μ y * Real.sqrt (a y ^ 3 * b y ^ 6) * c i ^ 3
    rw [mul_pow, hreg]
    ring
  · refine ⟨fun y => mul_nonneg hv.pos.le (Real.sqrt_nonneg _),
      hv.pos.le, Or.inr ⟨6, by decide, hv.weight, ?_⟩⟩
    have eq (y : S) : l y ^ 6 = c j ^ 6 * conditional W μ x y := by
      dsimp only [l]
      rw [mul_pow, show (6 : ℕ) = 2 * 3 by decide, pow_mul (Real.sqrt (a y)),
        Real.sq_sqrt (ha y)]
      exact congrArg (_ * ·) (hu.eq y)
    simp only [eq,mul_left_comm (μ _) (c j ^ 6), ← mul_sum, cond_mean h hx, mul_one, le_refl]
  · intro y
    calc
      _ = (c i * ((Real.sqrt (a y)) ^ 2)) * (c j * b y) := by unfold g l; ring
      _ = _ := by
        rw [Real.sq_sqrt (ha y)]
        unfold a b
        rw [mul_div_cancel₀ _ hu.pos.ne',mul_div_cancel₀ _ hv.pos.ne']

end Cubic.Stability
