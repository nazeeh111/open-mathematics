import ProjectionBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Finite steps in the two-block argument. The mask estimates, matrix
derivatives and limiting statements belong to the accompanying paper. -/

noncomputable section
namespace CriticalFrames.Pairs
open Finset Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem log_mean (w x : ι → ℝ) (z : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 < x i) (hs : ∑ i, w i = 1)
    (hz : 0 < z) (he : ∑ i, w i * x i = z) :
    ∑ i, w i * log (x i) ≤ log z := by
  have step (i : ι) : log (x i) ≤ log z + (x i / z - 1) := by
    have h := log_le_sub_one_of_pos (div_pos (hx i) hz)
    rw [log_div (hx i).ne' hz.ne'] at h
    linarith only [h]
  calc
    _ ≤ ∑ i, w i * (log z + (x i / z - 1)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (hw i)
    _ = log z := by
      simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
        div_eq_mul_inv, ← mul_assoc, ← sum_mul, hs, he, mul_inv_cancel₀ hz.ne', one_mul,
        sub_self, add_zero]

/-- The common sampling law is essential. All arrays use the same w. -/
theorem joint_mean (w : ι → ℝ) (x : κ → ι → ℝ) (z : κ → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ j i, 0 < x j i) (hz : ∀ j, 0 < z j)
    (he : ∀ j, ∑ i, w i * x j i = z j)
    (hb : ∀ i, c ≤ ∑ j, log (x j i)) : c ≤ ∑ j, log (z j) := by
  calc
    c = ∑ i, w i * c := by rw [← sum_mul,hs,one_mul]
    _ ≤ ∑ i, w i * (∑ j, log (x j i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hw i)
    _ = ∑ j, ∑ i, w i * log (x j i) := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ j, log (z j) :=
      sum_le_sum fun j _ => log_mean w (x j) (z j) hw (hx j) hs (hz j) (he j)

/-- The algorithm can choose a common branch without increasing the
product of conditional means. The comparison is in log coordinates. -/
theorem common_branch [Nonempty ι] (w : ι → ℝ) (x : κ → ι → ℝ) (z : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ j i, 0 < x j i) (hz : ∀ j, 0 < z j)
    (he : ∀ j, ∑ i, w i * x j i = z j) :
    ∃ i, (∑ j, log (x j i)) ≤ ∑ j, log (z j) := by
  obtain ⟨i, _, hi⟩ := exists_min_image (univ : Finset ι)
    (fun k => ∑ j, log (x j k)) univ_nonempty
  exact ⟨i, joint_mean w x z _ hw hs hx hz he (fun k => hi k (mem_univ k))⟩

/-- Balanced inclusion implies the half sum of the log gains. -/
theorem half_sum (w : ι → ℝ) (b : ι → κ → ℝ) (y : κ → ℝ)
    (hb : ∀ j, ∑ i, w i * b i j = 1/2) :
    (∑ i, w i * (∑ j, b i j * y j)) = (∑ j, y j)/2 := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, hb, ← mul_sum]
  ring

/-- A balanced reference field simultaneously bounds every
complementary product, including after an arbitrary gain change. -/
theorem balanced_pair (w x : ι → ℝ) (z u v : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i) (hs : ∑ i, w i = 1)
    (hz : 0 < z) (he : ∑ i, w i * x i = z)
    (hu : 0 < u) (hv : 0 < v)
    (hb : ∑ i, w i * log (x i) = (log u + log v)/2) :
    u*v ≤ z^2 := by
  have h := log_mean w x z hw hx hs hz he
  apply (log_le_log_iff (mul_pos hu hv) (pow_pos hz 2)).mp
  rw [log_mul hu.ne' hv.ne',log_pow]
  norm_num
  linarith only [h,hb]

/-- Conditional normalization costs at most the reciprocal
uniform inclusion fraction on each factor. -/
theorem conditional_pair (x y z h : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hh : z ≤ h) : (z*x)*(z*y) ≤ h^2*(x*y) := by
  calc
    _ = z^2*(x*y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hh 2) (mul_nonneg hx hy)

/-- A shared binary cutoff keeps squares of sums, even for opposite signs. -/
theorem common_mask (x : ι → ℝ) (a b : ℝ) :
    (∑ i, a * x i * b) * (∑ i, x i) = a*b*(∑ i, x i)^2 := by
  rw [← sum_mul,← mul_sum]
  ring

/-- Differentiate the three edges of a triangle in an outside coordinate. -/
theorem cycles (a b c u v w : ℝ) :
    (-u*v)*b*c + a*(-v*w)*c + a*b*(-w*u) =
      -(u*v*b*c + v*w*c*a + w*u*a*b) := by
  ring

/-- Four factors of the same weak sign do not cancel. -/
theorem same_sign (a b c d : ℝ)
    (h : (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) ∨
         (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0 ∧ d ≤ 0)) : 0 ≤ a*b*c*d := by
  rw [mul_assoc (a*b)]
  rcases h with ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩
  · exact mul_nonneg (mul_nonneg ha hb) (mul_nonneg hc hd)
  · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb)
      (mul_nonneg_of_nonpos_of_nonpos hc hd)

/-- Double count bad triples through their middle vertices. -/
theorem bad_triples (f g : ι → κ → ℝ) (v : ℝ)
    (h : ∀ i j, v * f i j ≤ g i j) :
    v * (∑ i, ∑ j, f i j) ≤ ∑ j, ∑ i, g i j := by
  simp only [mul_sum]
  rw [← sum_comm (f := g)]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

/-- Arithmetic for the degree-two coefficient estimate. -/
theorem capacity_step (b s c : ℝ) (hs : 2*s ≤ b) (hc : c ≤ b+2*s) :
    c ≤ 2*b := by linarith

/-- The product of two opposite exchanges eliminates both row gains. -/
theorem opposite (a b x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (a*x/y)*(b*y/x) = a*b := by
  field_simp
  ring

theorem exchange_score (a b t : ℝ) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (h1 : a*t ≤ 1) (h2 : b*t ≤ 1) :
    a*b*t^2 ≤ 1 := by
  calc
    _ = (a*t)*(b*t) := by ring
    _ ≤ 1*1 := mul_le_mul h1 h2 (mul_nonneg hb ht) zero_le_one
    _ = 1 := by norm_num

/-- A rational fourth-power bound certifies at least one of the two volumes. -/
theorem at_least_one (x y b : ℝ) (hb : 0 ≤ b) (h : x^2*y^2 ≤ b^4) :
    x ≤ b ∨ y ≤ b := by
  by_contra! hn
  have t : b*b < x*y := mul_lt_mul' hn.1.le hn.2 hb (hb.trans_lt hn.1)
  have s := mul_lt_mul' t.le t (mul_nonneg hb hb) ((mul_nonneg hb hb).trans_lt t)
  nlinarith only [h,s]

/-- Rounding two successive levels changes the required count by at
most three. This is the slack needed on each side of the ideal count. -/
theorem count_window (x y u v k : ℝ)
    (hx : |x-u| < 1) (hy : |y-v| < 1)
    (lo : 3 ≤ u-2*v) (hi : u-2*v ≤ k-3) :
    0 < x-2*y ∧ x-2*y < k := by
  rcases abs_lt.mp hx with ⟨l,r⟩
  rcases abs_lt.mp hy with ⟨s,t⟩
  constructor <;> linarith

/-- The rounded counts telescope to the prescribed coverage. -/
theorem slot_sum (r : ℕ → ℝ) (l : ℕ) (h : r l = 0) :
    ∑ i ∈ range l, (2:ℝ)^i * (r i-2*r (i+1)) = r 0 := by
  let w : ℕ → ℝ := fun k => 2^k*r k
  have e (i : ℕ) : (2:ℝ)^i * (r i-2*r (i+1)) = w i-w (i+1) := by
    unfold w
    rw [pow_succ]
    ring
  simp_rw [e]
  rw [sum_range_sub']
  simp [w,h]

end CriticalFrames.Pairs
end

#print axioms CriticalFrames.Pairs.log_mean
#print axioms CriticalFrames.Pairs.joint_mean
#print axioms CriticalFrames.Pairs.common_branch
#print axioms CriticalFrames.Pairs.half_sum
#print axioms CriticalFrames.Pairs.balanced_pair
#print axioms CriticalFrames.Pairs.conditional_pair
#print axioms CriticalFrames.Pairs.common_mask
#print axioms CriticalFrames.Pairs.cycles
#print axioms CriticalFrames.Pairs.same_sign
#print axioms CriticalFrames.Pairs.bad_triples
#print axioms CriticalFrames.Pairs.capacity_step
#print axioms CriticalFrames.Pairs.opposite
#print axioms CriticalFrames.Pairs.exchange_score
#print axioms CriticalFrames.Pairs.at_least_one
#print axioms CriticalFrames.Pairs.count_window
#print axioms CriticalFrames.Pairs.slot_sum
