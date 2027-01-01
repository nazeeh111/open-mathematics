import ProjectionBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp

/-! The rectangle estimate, a matrix identity for the two normalized
charts, the harmonic estimate for the gain ratios, and finite cycles. -/
noncomputable section
namespace CriticalFrames.Opposite
open Finset Real
open scoped Matrix

/-- Pairing opposite changes cancels the gains. -/
theorem invariant (r s p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (r * (p/q)) * (s * (q/p)) = r*s := by
  field_simp
  ring

theorem two_steps (a b d e f : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (he : 0 < e)
    (hb : b ≤ a*d) (hf : f ≤ a*e) (hb0 : 0 ≤ b) :
    b*f / (d*e) ≤ a^2 := by
  apply (div_le_iff₀ (mul_pos hd he)).mpr
  calc b*f ≤ b*(a*e) := mul_le_mul_of_nonneg_left hf hb0
       _ ≤ (a*d)*(a*e) := mul_le_mul_of_nonneg_right hb (mul_nonneg ha he.le)
       _ = a^2*(d*e) := by ring

theorem rectangle (u v q : ℝ) (hq : 1 ≤ q)
    (h1 : |u*v| ≤ q) (h2 : |(u-1)*(v-1)| ≤ q) : |u| ≤ 3*q := by
  by_cases h : |u| ≤ 1
  · linarith
  have p := abs_nonneg v
  have a : |u|-1 ≤ |u-1| := by
    have e := abs_add_le (u-1) 1
    rw [sub_add_cancel,abs_one] at e
    linarith
  have b : 1-|v| ≤ |v-1| := by
    have e := abs_add_le (1-v) v
    rw [sub_add_cancel,abs_one,abs_sub_comm] at e
    linarith
  rw [abs_mul] at h1 h2
  have c := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ |u|-1)
  have d := mul_le_mul_of_nonneg_right a (abs_nonneg (v-1))
  nlinarith only [hq,h1,h2,p,c,d]

/-- If a split is k opposite swaps away from the starting one,
the product lower bound and an upper bound on the other factor suffice. -/
theorem minor_lower (p q a b : ℝ) (k : ℕ) (hp : 0 ≤ p) (ha : 0 < a) (hb : 0 < b)
    (hl : 1 ≤ (p*q)*a^k) (hu : q ≤ b^k) : 1/(b*a)^k ≤ p := by
  apply (div_le_iff₀ (pow_pos (mul_pos hb ha) k)).mpr
  apply hl.trans
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp) (pow_pos ha _).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant of an orthogonality cut after the row sets and columns
have been selected. S is the contribution of the remaining rows. -/
theorem cut_det (U Y S : Matrix ι ι ℝ) (g : ι → ℝ)
    (h : Uᵀ * Matrix.diagonal g * Y + S = 0) :
    |U.det| * |∏ i,g i| * |Y.det| = |S.det| := by
  have e := congrArg Matrix.det (eq_neg_of_add_eq_zero_left h)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, Matrix.det_neg] at e
  rw [← abs_mul,← abs_mul,e,abs_mul,abs_pow]
  simp

theorem isolate (a b p q x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hp : 0 < p) (hu : a*x*b ≤ q) (hm : 1 ≤ a*p) (hn : 1 ≤ b*p) :
    x ≤ q*p^2 := by
  calc
    x ≤ (a*p)*x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm hx
    _ ≤ (a*p)*x*(b*p) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hn
        (mul_nonneg (mul_nonneg ha hp.le) hx)
    _ = (a*x*b)*p^2 := by ring
    _ ≤ q*p^2 := mul_le_mul_of_nonneg_right hu (sq_nonneg p)

def harmonic (k : ℕ) : ℝ := ∑ i ∈ range k, 1/((i:ℝ)+1)

theorem harmonic_step (k : ℕ) :
    harmonic (k+1) = harmonic k + 1/((k:ℝ)+1) := by
  simp [harmonic,sum_range_succ]

theorem prefix_log (g : ℕ → ℝ) (c : ℝ) (k : ℕ) (hg : ∀ i, 0 < g i)
    (hc : 0 < c) (h : (∏ i ∈ range k, g i) ≤ (c*g k)^k) :
    (∑ i ∈ range k, log (g i)) ≤ (k:ℝ)*(log (g k)+log c) := by
  have z := log_le_log (prod_pos fun i _ => hg i) h
  rw [log_prod _ _ (fun i _ => (hg i).ne'),log_pow,log_mul hc.ne' (hg k).ne',add_comm] at z
  exact z

/-- The average of the first k entries can fall by at most a/(k+1)
when a new one is appended. We write the claim without averages. -/
theorem mean_step (x a d h s : ℝ) (k : ℕ) (hk : 0 < (k:ℝ))
    (h1 : (k:ℝ)*(x-a*(h-1)) ≤ s) (h2 : s ≤ (k:ℝ)*(d+a)) :
    ((k:ℝ)+1)*(x-a*(h+1/((k:ℝ)+1)-1)) ≤ s+d := by
  have e : x-a*(h-1) ≤ d+a := le_of_mul_le_mul_left (h1.trans h2) hk
  have f : ((k:ℝ)+1)*(1/((k:ℝ)+1)) = 1 := by
    exact mul_one_div_cancel (by linarith)
  have r := congrArg (fun t : ℝ => a*t) f
  dsimp at r
  nlinarith only [r,h1,e]

theorem prefix_mean (d : ℕ → ℝ) (a : ℝ) (m : ℕ)
    (h : ∀ k ≤ m, (∑ i ∈ range k, d i) ≤ (k:ℝ)*(d k+a)) :
    ∀ k ≤ m, 0 < k → (k:ℝ)*(d 0-a*(harmonic k-1)) ≤ ∑ i ∈ range k,d i := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro hkm _
    by_cases hk : k=0
    · subst k
      simp [harmonic]
    rw [sum_range_succ,harmonic_step,Nat.cast_succ]
    have ha : k ≤ m := by omega
    exact mean_step _ _ _ _ _ k (Nat.cast_pos.mpr (by omega))
      (ih ha (by omega)) (h k ha)

theorem harmonic_drop (d : ℕ → ℝ) (a : ℝ) (m : ℕ) (hm : 0 < m)
    (h : ∀ k ≤ m, (∑ i ∈ range k, d i) ≤ (k:ℝ)*(d k+a)) :
    d 0 - d m ≤ a * harmonic m := by
  have u := (prefix_mean d a m h m le_rfl hm).trans (h m le_rfl)
  have t := le_of_mul_le_mul_left u (Nat.cast_pos.mpr hm)
  linarith only [t]

theorem ratio_drop (g : ℕ → ℝ) (c : ℝ) (m : ℕ) (hm : 0 < m)
    (hg : ∀ i, 0 < g i) (hc : 0 < c)
    (h : ∀ k ≤ m, (∏ i ∈ range k, g i) ≤ (c*g k)^k) :
    log (g 0) - log (g m) ≤ log c * harmonic m :=
  harmonic_drop (fun i => log (g i)) (log c) m hm
    (fun k hk => prefix_log g c k hg hc (h k hk))

theorem two_ends (x y l r a : ℝ) (hl : x-l ≤ a) (hr : r-y ≤ a) (hc : l ≤ r) :
    x-y ≤ 2*a := by linarith only [hl,hr,hc]

/-- Any directed cycle gives a lower certificate for every choice of
logarithmic row gains. -/
theorem cycle (x w : ℕ → ℝ) (k : ℕ) (b : ℝ) (hc : x k=x 0)
    (hw : ∀ i < k, w i + (x (i+1)-x i) ≤ b) :
    ∑ i ∈ range k, w i ≤ (k:ℝ)*b := by
  have h := sum_le_sum (s := range k) (f := fun i => w i+(x (i+1)-x i))
    (g := fun _ => b) (fun i hi => hw i (mem_range.mp hi))
  rw [sum_add_distrib, sum_range_sub x, hc, sub_self, add_zero, sum_const,
    card_range,nsmul_eq_mul] at h
  exact h

end CriticalFrames.Opposite
end
#print axioms CriticalFrames.Opposite.invariant
#print axioms CriticalFrames.Opposite.two_steps
#print axioms CriticalFrames.Opposite.rectangle
#print axioms CriticalFrames.Opposite.minor_lower
#print axioms CriticalFrames.Opposite.cut_det
#print axioms CriticalFrames.Opposite.isolate
#print axioms CriticalFrames.Opposite.harmonic_step
#print axioms CriticalFrames.Opposite.prefix_log
#print axioms CriticalFrames.Opposite.mean_step
#print axioms CriticalFrames.Opposite.prefix_mean
#print axioms CriticalFrames.Opposite.harmonic_drop
#print axioms CriticalFrames.Opposite.ratio_drop
#print axioms CriticalFrames.Opposite.two_ends
#print axioms CriticalFrames.Opposite.cycle
