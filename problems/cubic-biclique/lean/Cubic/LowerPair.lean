import Cubic.Bic
import Cubic.Eta
import Cubic.LowerPairBasic

/-!
# Conditioning on an edge between disjoint triangles

After deleting both endpoints there are two wheels, k edges between their
surviving pairs, and 2 − k outside edges at each pair. The joint spin law
has a negative correlation inequality for equal observables. This lets
each side of the edge use a full independent copy of the same moment bound.
-/

noncomputable section
namespace Cubic
open Finset

namespace Pair
variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

/-- Two-factor Hölder on a probability space, using positive upper bounds
for the means. Allowing either exponent to vanish covers k = 0 and k = 2. -/
private lemma weighted_product {m f g : S → ℝ} {a b F G : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hm1 : ∑ i, m i = 1) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hF : 0 < F) (hG : 0 < G) (hf' : ∑ i, m i * f i ≤ F) (hg' : ∑ i, m i * g i ≤ G) :
    (∑ i, m i * (f i ^ a * g i ^ b)) ≤ F ^ a * G ^ b := by
  refine affine_bound hm hm1 ha hb hF hG
    (mul_pos (Real.rpow_pos_of_pos hF a) (Real.rpow_pos_of_pos hG b)) hf' hg' ?_
  intro i
  rw [mul_div_mul_comm, ← Real.div_rpow (hf i) hF.le, ← Real.div_rpow (hg i) hG.le]
  simpa only [Real.one_rpow, mul_one] using
    Real.geom_mean_le_arith_mean3_weighted ha hb (sub_nonneg.mpr hab)
      (div_nonneg (hf i) hF.le) (div_nonneg (hg i) hG.le) zero_le_one (by ring)

private lemma side_mean (h : Normal W μ) (hK : 0 < K W μ)
    {d₀ : ℝ} (hR : (∑ x, μ x * wheel W μ x) ≤ K W μ ^ d₀)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    (∑ x, μ x * (wheel W μ x ^ u * outer W μ x ^ v)) ≤ K W μ ^ (d₀ * u + v) := by
  rw [Real.rpow_add hK, Real.rpow_mul hK.le]
  exact weighted_product h.mass h.prob (wheel_nonneg h) (outer_nonneg h)
    hu hv huv (Real.rpow_pos_of_pos hK _) hK hR (outer_mean h).le

private lemma joint_mean (h : Normal W μ) {f : S → ℝ} {T : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hmean : ∑ x, μ x * f x ≤ T) :
    (∑ z, weight W μ z * (f z.1 * f z.2)) ≤ T ^ 2 :=
  (pair_square_le h f).trans (pow_le_pow_left₀
    (sum_nonneg fun i _ => mul_nonneg (h.mass i) (hf i)) hmean 2)

private lemma joint_product (h : Normal W μ) (hK : 0 < K W μ)
    {f : S → ℝ} {p q T : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hmean : ∑ z, weight W μ z * (f z.1 * f z.2) ≤ T) (hT : 0 < T)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q + p ≤ 1) :
    (∑ z, weight W μ z * (crossing W μ z.1 z.2 ^ q * (f z.1 * f z.2) ^ p)) ≤
    K W μ ^ q * T ^ p :=
  weighted_product (S := S × S) (m := weight W μ)
    (f := fun z : S × S => crossing W μ z.1 z.2) (g := fun z : S × S => f z.1 * f z.2)
    (a := q) (b := p) (F := K W μ) (G := T)
    (weight_nonneg h) (weight_mass h) (fun z => crossing_nonneg h z.1 z.2)
    (fun z => mul_nonneg (hf z.1) (hf z.2)) hq hp hpq hK hT (crossing_mean h).le hmean

private lemma product_exp {x : ℝ} (hx : 0 < x) (p q d : ℝ) :
    x ^ q * ((x ^ d) ^ 2) ^ p = x ^ (q + d * 2 * p) := by
  rw [Real.rpow_add hx, Real.rpow_mul hx.le (d * 2) p, Real.rpow_mul hx.le d 2, Real.rpow_two]

/-- The two observables under the joint law are bounded by their squared mean.
The remaining Hölder weight is assigned to the crossing term. -/
private lemma crossing_holder (h : Normal W μ) (hK : 0 < K W μ)
    {f : S → ℝ} {p q d : ℝ} (hf : ∀ i, 0 ≤ f i) (hmean : ∑ x, μ x * f x ≤ K W μ ^ d)
    (hp : 0 < p) (hq : 0 ≤ q) (hpq : q + p ≤ 1) :
    (∑ z, weight W μ z * (crossing W μ z.1 z.2 ^ q * (f z.1 * f z.2) ^ p)) ≤
    K W μ ^ (q + d * 2 * p) :=
  (joint_product h hK hf (joint_mean h hf hmean) (pow_pos (Real.rpow_pos_of_pos hK d) 2)
    hp.le hq hpq).trans_eq (product_exp hK p q d)

private lemma side_power {x y a b p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) :
    (x ^ (a / p) * y ^ (b / p)) ^ p = x ^ a * y ^ b := by
  rw [Real.mul_rpow (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _),
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']

private lemma regroup (r s c u v : ℝ) : r * s * c * u * v = c * (r * u * (s * v)) := by
  ring

private lemma group_sides {f : S → ℝ} {p a b q : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf_pow : ∀ x, f x ^ p = wheel W μ x ^ a * outer W μ x ^ b) :
    (∑ x, μ x * ∑ y, μ y * W x y *
      (wheel W μ x ^ a * wheel W μ y ^ a * crossing W μ x y ^ q *
        outer W μ x ^ b * outer W μ y ^ b)) =
    ∑ z, weight W μ z * (crossing W μ z.1 z.2 ^ q * (f z.1 * f z.2) ^ p) := by
  rw [pair_sum W μ (fun x y => crossing W μ x y ^ q * (f x * f y) ^ p)]
  refine sum_congr rfl fun x _ => congrArg (μ x * ·) ?_
  refine sum_congr rfl fun y _ => congrArg (μ y * W x y * ·) ?_
  rw [Real.mul_rpow (hf x) (hf y), hf_pow, hf_pow]
  exact regroup _ _ _ _ _

private lemma pair_product (h : Normal W μ) (hK : 0 < K W μ)
    {d₀ : ℝ} (hR : (∑ x, μ x * wheel W μ x) ≤ K W μ ^ d₀)
    {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hq' : q < 1)
    (hab : a + b ≤ 1 - q) :
    (∑ x, μ x * ∑ y, μ y * W x y *
      (wheel W μ x ^ a * wheel W μ y ^ a * crossing W μ x y ^ q *
        outer W μ x ^ b * outer W μ y ^ b)) ≤
      K W μ ^ (q + 2 * (d₀ * a + b)) := by
  let p := 1 - q
  have hp : 0 < p := sub_pos.mpr hq'
  have hpq : q + p ≤ 1 := (add_comm q p).trans_le (sub_add_cancel 1 q).le
  let f (x : S) := wheel W μ x ^ (a / p) * outer W μ x ^ (b / p)
  let d := d₀ * (a / p) + b / p
  have hf (x : S) : 0 ≤ f x := mul_nonneg
    (Real.rpow_nonneg (wheel_nonneg h x) _) (Real.rpow_nonneg (outer_nonneg h x) _)
  have hf_pow (x : S) : f x ^ p = wheel W μ x ^ a * outer W μ x ^ b :=
    side_power (wheel_nonneg h x) (outer_nonneg h x) hp
  have hf_mean : ∑ x, μ x * f x ≤ K W μ ^ d :=
    side_mean h hK hR (div_nonneg ha hp.le) (div_nonneg hb hp.le)
      (by rw [← add_div]; exact (div_le_one hp).mpr hab)
  have hd : d * 2 * p = 2 * (d₀ * a + b) := by
    calc
      _ = 2 * (d₀ * (a / p * p) + b / p * p) := by dsimp only [d]; ring
      _ = _ := by rw [div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
  rw [group_sides hf hf_pow, ← hd]
  exact crossing_holder h hK hf hf_mean hp hq hpq

private lemma wheel_price (W : Matrix S S ℝ) (μ : S → ℝ) (x : S) :
    cost W (tilt W μ x) (tilt W μ x) 2 2 = wheel W μ x ^ (1 / 4 : ℝ) := by
  norm_num [cost, wheel]

private lemma base_price (W : Matrix S S ℝ) (μ : S → ℝ) :
    cost W μ μ 3 3 = K W μ ^ (1 / 9 : ℝ) := by
  norm_num [cost, K]

end Pair

open Pair

/-- Third moment of the tilted edge cost in a one-vertex deletion. -/
theorem wheel_cost_bound {S : Type*} [Fintype S] [DecidableEq S]
    {W : Matrix S S ℝ} {μ : S → ℝ} (h : Normal W μ)
    {d₀ : ℝ} (hR : (∑ x, μ x * wheel W μ x) ≤ K W μ ^ d₀) :
    (∑ x, μ x * cost W (tilt W μ x) (tilt W μ x) 2 2 ^ 3) ≤
      (eta (K W μ) d₀ * (cost W μ μ 3 3 * cost W μ μ 3 3)) ^ 3 := by
  have hK := zero_lt_one.trans_le (one_le_K h)
  have hw := side_mean h hK hR (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (show (0 : ℝ) ≤ 0 from le_rfl) (by norm_num)
  simp only [Real.rpow_zero, mul_one, add_zero] at hw
  calc
    _ = ∑ x, μ x * wheel W μ x ^ (3 / 4 : ℝ) := by
      refine sum_congr rfl fun x _ => ?_
      rw [wheel_price, ← Real.rpow_mul_natCast (wheel_nonneg h x)]
      norm_num
    _ ≤ K W μ ^ (d₀ * (3 / 4)) := hw
    _ = _ := by
      rw [base_price, eta, ← Real.rpow_add hK, ← Real.rpow_add hK,
        ← Real.rpow_mul_natCast hK.le]
      congr 1
      push_cast
      ring

/-- The affected edges in the old cubic graph have total cost exponent (11 − k)/9. -/
theorem pair_bound {S : Type*} [Fintype S] [DecidableEq S]
    {W : Matrix S S ℝ} {μ : S → ℝ} (h : Normal W μ)
    {d₀ : ℝ} (hR : (∑ x, μ x * wheel W μ x) ≤ K W μ ^ d₀) (k : ℕ) (hk : k ≤ 2) :
    (∑ x, μ x * ∑ y, μ y * W x y *
      (cost W (tilt W μ x) (tilt W μ x) 2 2 * cost W (tilt W μ y) (tilt W μ y) 2 2 *
        cost W (tilt W μ x) (tilt W μ y) 2 2 ^ k *
        cost W (tilt W μ x) μ 2 3 ^ (2-k) * cost W (tilt W μ y) μ 2 3 ^ (2-k))) ≤
      eta (K W μ) d₀ ^ 2 * (cost W μ μ 3 3) ^ (11-k) := by
  have hK := one_le_K h
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨hq, hab, hend⟩ := exponents hk
  have hcross (x y : S) : cost W (tilt W μ x) (tilt W μ y) 2 2 ^ k =
      crossing W μ x y ^ ((1 / 4 : ℝ) * k) := by
    rw [Real.rpow_mul_natCast (crossing_nonneg h x y)]
    norm_num [cost, crossing]
  have hout (x : S) : cost W (tilt W μ x) μ 2 3 ^ (2-k) =
      outer W μ x ^ ((1 / 6 : ℝ) * ↑(2-k)) := by
    rw [Real.rpow_mul_natCast (outer_nonneg h x)]
    norm_num [cost, outer]
  rw [base_price, eta, ← Real.rpow_mul_natCast hK'.le, ← Real.rpow_mul_natCast hK'.le,
    ← Real.rpow_add hK']
  simp only [hcross, wheel_price, hout]
  refine (pair_product h hK' hR (by norm_num) (by positivity) (by positivity) hq hab).trans
    (Real.rpow_le_rpow_of_exponent_le hK ?_)
  rw [Nat.cast_ofNat]
  linarith only [hend]

end Cubic
