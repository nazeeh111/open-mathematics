import ProjectionBase
import Mathlib.Data.Finset.Max

/-! Finite inequalities for finding unequal volumes and testing a fixed row core.
The analytic estimates for angles and the concentration and asymptotic
arguments are separate hypotheses or are given only in the paper. -/
noncomputable section
namespace CriticalFrames.Search
open Finset
open CriticalFrames.Geometry

/-- Conditional mean and variance of the centered Bernoulli displacement. -/
theorem step_moments (p b : ℝ) :
    p * ((p-1)*b) + (1-p)*(p*b) = 0 ∧
    p * ((p-1)*b)^2 + (1-p)*(p*b)^2 = p*(1-p)*b^2 := by
  constructor <;> ring

/-- Updating the residual rank fraction in a diagonal entry. -/
theorem recenter (d p x i t z : ℝ) :
    (x + (i-z)*t) - (p + (p-z)*d) - (x-p) =
      (i-p)*d + (i-z)*(t-d) := by ring

/-- After averaging over the Bernoulli choice, deleting the diagonal
from the ordered pair sum can only reduce the second moment. -/
theorem off_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (p : ℝ) (h : ∑ j, w j ^ 2 = p*(1-p)) :
    (∑ j, ∑ k ∈ univ.erase j, w j ^ 2 * w k ^ 2) ≤ (p*(1-p))^2 := by
  calc
    _ ≤ ∑ j, ∑ k, w j ^ 2 * w k ^ 2 := by
      exact sum_le_sum (fun j _ => sum_le_sum_of_subset_of_nonneg (erase_subset j univ)
        (fun k _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = _ := by
      simp only [← mul_sum, ← sum_mul, h]
      ring

/-- The upper bound on the mean controls even very large exceptional terms. -/
theorem excess_mass {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (h : ∑ i, a i ≤ ∑ _i : ι, (1:ℝ)) :
    ∑ i, |a i - 1| ≤ 2 * ∑ i, max (1 - a i) 0 := by
  have e : ∀ i, |a i - 1| = a i - 1 + 2 * max (1 - a i) 0 := by
    intro i
    rcases le_total (a i) 1 with hi | hi
    · rw [abs_of_nonpos (sub_nonpos.mpr hi),max_eq_left (sub_nonneg.mpr hi)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hi),max_eq_right (sub_nonpos.mpr hi)]
      ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith only [h]

/-- A rounded maximizer attains the weighted mean up to twice the grid error. -/
theorem choose_child {ι : Type*} [Fintype ι]
    (w truth approx : ι → ℝ) (ε : ℝ) (j : ι)
    (hw : ∀ i, 0 ≤ w i) (hone : ∑ i, w i = 1)
    (ha : ∀ i, |truth i - approx i| ≤ ε)
    (hj : ∀ i, approx i ≤ approx j) :
    (∑ i, w i * truth i) ≤ truth j + 2*ε := by
  calc
    _ ≤ ∑ i, w i * (truth j + 2*ε) := by
      refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i))
      linarith only [(abs_le.mp (ha i)).2, (abs_le.mp (ha j)).1, hj i]
    _ = _ := by rw [← sum_mul,hone,one_mul]

/-- Telescoping the decreasing coefficient of the second potential. -/
theorem ramp (V : ℕ → ℝ) (T : ℕ) (gain loss : ℝ)
    (start : 0 ≤ V 0)
    (h : ∀ t < T, gain * ((T:ℝ)-(t:ℝ)-1) - loss ≤ V (t+1) - V t) :
    gain * (T:ℝ) * ((T:ℝ)-1) / 2 - loss*T ≤ V T := by
  have e (k : ℕ) (hk : k ≤ T) :
      gain * (k:ℝ) * (2*(T:ℝ)-(k:ℝ)-1) / 2 - loss*k ≤ V k := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      have hf := h k hk
      have hi := ih (Nat.le_of_succ_le hk)
      push_cast
      linarith only [hf,hi]
  linarith only [e T (le_refl _)]

/-- Any nonnegative weighting stays between the extreme layer means.
The form avoids division and also covers empty layers. -/
theorem layer_bounds {ι : Type*} [Fintype ι]
    (counts mass weight : ι → ℝ) {lo hi : ℝ}
    (hw : ∀ i, 0 ≤ weight i)
    (h : ∀ i, lo*counts i ≤ mass i ∧ mass i ≤ hi*counts i) :
    lo * (∑ i, weight i * counts i) ≤ ∑ i, weight i * mass i ∧
    (∑ i, weight i * mass i) ≤ hi * (∑ i, weight i * counts i) := by
  rw [mul_sum,mul_sum]
  constructor
  · refine sum_le_sum (fun i _ => ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i).1 (hw i)
  · refine sum_le_sum (fun i _ => ?_)
    rw [mul_left_comm hi]
    exact mul_le_mul_of_nonneg_left (h i).2 (hw i)

/-- One inclusion or exclusion can retain any achieved lower average. -/
theorem round_up {u v a b t : ℝ} (h : t*(a+b) ≤ u+v) :
    t*a ≤ u ∨ t*b ≤ v := by
  by_cases h₁ : t*a ≤ u
  · exact .inl h₁
  · exact .inr (by linarith only [h,h₁])

/-- One inclusion or exclusion can retain any achieved upper average. -/
theorem round_down {u v a b t : ℝ} (h : u+v ≤ t*(a+b)) :
    u ≤ t*a ∨ v ≤ t*b := by
  by_cases h₁ : u ≤ t*a
  · exact .inl h₁
  · exact .inr (by linarith only [h,h₁])

/-- Two tests control the response on their whole unit circle. -/
theorem plane_response {m : ℕ} (x y : Vec m) {a b L : ℝ}
    (ha : a^2+b^2=1) (hx : Geometry.sq x ≤ L) (hy : Geometry.sq y ≤ L) :
    Geometry.sq (a • x + b • y) ≤ 2*L := by
  have h : ∀ i, (a*x i+b*y i)^2 ≤ x i ^ 2 + y i ^ 2 := by
    intro i
    nlinarith only [sq_nonneg (b*x i-a*y i),
      congrArg (fun t : ℝ => t*(x i ^ 2+y i ^ 2)) ha]
  rw [sq_sum] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have k := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib] at k
  linarith only [k,hx,hy]

/-- A dual test returning u·x=||v||² certifies a small output
whenever ||u||=1 and the output of x equals v. -/
theorem probe_quotient {m : ℕ} (u v x : Vec m) (hu : Geometry.sq u = 1)
    (h : ip u x = Geometry.sq v) : Geometry.sq v ^ 2 ≤ Geometry.sq x := by
  simpa only [h,hu,one_mul] using ip_sq u x

/-- The sum over cores. R is the local lower sum, B the angular constant,
M the size on the (m-1)-sets, d the square root of an angular gap, and
Z the reciprocal computed by the two Euclidean probes. -/
theorem core_moment {C J : Type*} [Fintype C] [Fintype J]
    (M : J → ℝ) (d u : C → J → ℝ) (Z : C → ℝ)
    {R B : ℝ} (hr : 0 ≤ R) (hb : 0 ≤ B)
    (localSum : ∀ c, R ≤ ∑ j, M j * (d c j * u c j))
    (lift : ∀ c, Z c ^ 2 * (∑ j, d c j ^ 2 * (∑ b, u b j ^ 2)) ≤ B) :
    R^2 * (∑ c, Z c ^ 2) ≤ (∑ j, M j ^ 2) * B := by
  let W j := ∑ c, Z c ^ 2 * d c j * u c j
  let s := ∑ c, Z c ^ 2
  have hs : 0 ≤ s := sum_nonneg (fun c _ => sq_nonneg _)
  have lower : R*s ≤ ∑ j, M j * W j := by
    unfold s W
    simp only [mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun j c => M j * (Z c ^ 2 * d c j * u c j))]
    refine sum_le_sum (fun c _ => ?_)
    have h := mul_le_mul_of_nonneg_left (localSum c) (sq_nonneg (Z c))
    rw [mul_sum] at h
    convert h using 1
    · ring
    · refine sum_congr rfl (fun j _ => ?_)
      ring
  have upper : (∑ j, W j ^ 2) ≤ s*B := by
    calc
      _ ≤ ∑ j, ∑ c, Z c ^ 2 * (Z c ^ 2 * (d c j ^ 2 * (∑ b, u b j ^ 2))) := by
        refine sum_le_sum (fun j _ => ?_)
        refine (sum_mul_sq_le_sq_mul_sq univ (fun c => Z c ^ 2 * d c j)
          (fun c => u c j)).trans ?_
        rw [sum_mul]
        refine sum_le_sum (fun c _ => ?_)
        exact le_of_eq (by ring)
      _ ≤ s*B := by
        rw [sum_comm]
        unfold s
        rw [sum_mul]
        refine sum_le_sum (fun c _ => ?_)
        have h := mul_le_mul_of_nonneg_left (lift c) (sq_nonneg (Z c))
        simpa only [mul_sum] using h
  rcases hs.eq_or_lt with h | h
  · change R^2 * s ≤ _
    rw [← h,mul_zero]
    exact mul_nonneg (sum_nonneg (fun j _ => sq_nonneg _)) hb
  · apply le_of_mul_le_mul_right _ h
    change R^2*s*s ≤ _
    calc
      _ = (R*s)^2 := by ring
      _ ≤ (∑ j, M j * W j)^2 := pow_le_pow_left₀ (mul_nonneg hr hs) lower 2
      _ ≤ (∑ j, M j ^ 2) * (∑ j, W j ^ 2) := sum_mul_sq_le_sq_mul_sq univ M W
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left upper (sum_nonneg (s:=univ)
          (fun j _ => sq_nonneg (M j)))
        convert h₁ using 1
        ring

/-- A single replacement in the contraction argument for a Rademacher supremum.
The upper bound is assumed for either ordering of a pair. -/
theorem sign_replacement {ι : Type*} (f a : ι → ℝ) (s : ℝ)
    (bound : ∀ x y, f x + f y + a x - a y ≤ s) (x y : ι) :
    f x + f y + |a x| - |a y| ≤ s := by
  rcases le_total 0 (a x) with hx | hx
  · rw [abs_of_nonneg hx]
    linarith only [bound x y,le_abs_self (a y)]
  · rw [abs_of_nonpos hx]
    linarith only [bound y x,neg_le_abs (a y)]

/-- A balanced sign reveal with two possible values at distance at most two
contributes at most one to the variance. -/
theorem sign_variance {x y : ℝ} (h : |x-y| ≤ 2) :
    (x^2 + y^2)/2 ≤ ((x+y)/2)^2+1 := by
  have t := pow_le_pow_left₀ (abs_nonneg (x-y)) h 2
  rw [sq_abs] at t
  linarith only [t]

/-- A signal pair attaining the ratio on a chosen block. The first vector
is the direction tested on the block. The second kills its complement. -/
theorem exact_pair {n m : ℕ} (A : Rows n m) (B : Finset (Fin n))
    (u v : Vec m) (dom : ∀ i ∈ B, |A i u| ≤ |A i v|)
    (off : ∀ i ∉ B, A i v = 0) :
    (∑ i, (|A i (u+v)| - |A i (u-v)|)^2) = 4 * ∑ i ∈ B, (A i u)^2 := by
  classical
  have ho : ∀ i ∈ (univ : Finset (Fin n)), i ∉ B →
      (|A i (u+v)| - |A i (u-v)|)^2 = 0 := by
    intro i _ hi
    simp [off i hi]
  rw [← sum_subset (subset_univ B) ho, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [map_add,map_sub]
  rcases le_total 0 (A i v) with hp | hn
  · have hx := dom i hi
    rw [abs_of_nonneg hp] at hx
    rw [abs_of_nonneg (show 0 ≤ A i u + A i v by linarith [(abs_le.mp hx).1]),
        abs_of_nonpos (sub_nonpos.mpr (abs_le.mp hx).2)]
    ring
  · have hx := dom i hi
    rw [abs_of_nonpos hn] at hx
    rw [abs_of_nonpos (show A i u + A i v ≤ 0 by linarith [(abs_le.mp hx).2]),
        abs_of_nonneg (show 0 ≤ A i u - A i v by linarith [(abs_le.mp hx).1])]
    ring

end CriticalFrames.Search

#print axioms CriticalFrames.Search.step_moments
#print axioms CriticalFrames.Search.recenter
#print axioms CriticalFrames.Search.off_diagonal
#print axioms CriticalFrames.Search.excess_mass
#print axioms CriticalFrames.Search.choose_child
#print axioms CriticalFrames.Search.ramp
#print axioms CriticalFrames.Search.layer_bounds
#print axioms CriticalFrames.Search.round_up
#print axioms CriticalFrames.Search.round_down
#print axioms CriticalFrames.Search.plane_response
#print axioms CriticalFrames.Search.probe_quotient
#print axioms CriticalFrames.Search.core_moment
#print axioms CriticalFrames.Search.sign_replacement
#print axioms CriticalFrames.Search.sign_variance
#print axioms CriticalFrames.Search.exact_pair
