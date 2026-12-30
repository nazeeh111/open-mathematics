import MeanExchange
import Mathlib.Data.Finset.Max

/-! Finite arguments for row weighting and estimates for all error norms.
In the application R a i is the squared reading at label i on a null
direction a. All ratios in the certificate are cleared of denominators. -/

noncomputable section
open Finset
namespace CriticalFrames.Weights

variable {ι α : Type} [Fintype ι]
  {R : α → ι → ℝ} {w u : ι → ℝ} {L H : ℝ}

def total (r v : ι → ℝ) : ℝ := ∑ i, v i * r i

def Floor (R : α → ι → ℝ) (v : ι → ℝ) (x : ℝ) : Prop :=
  ∀ a i, 0 < R a i → x * total (R a) v ≤ v i * R a i

def Witnesses (R : α → ι → ℝ) (v : ι → ℝ) (x : ℝ) : Prop :=
  ∀ i, ∃ a, 0 < R a i ∧ v i * R a i ≤ x * total (R a) v

theorem total_pos {r : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hr : ∀ i, 0 ≤ r i) {k : ι} (hk : 0 < r k) : 0 < total r u := by
  exact sum_pos' (fun j _ => mul_nonneg (hu j).le (hr j))
    ⟨k, mem_univ k, mul_pos (hu k) hk⟩

theorem compare_total {r : ι → ℝ} {i : ι} (hr : ∀ k, 0 ≤ r k)
    (h : ∀ k, u i * w k ≤ u k * w i) :
    u i * total r w ≤ w i * total r u := by
  unfold total
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro k _
  simpa only [← mul_assoc, mul_comm (w i) (u k)] using
    mul_le_mul_of_nonneg_right (h k) (hr k)

variable [Nonempty ι]

theorem upper (hr : ∀ a i, 0 ≤ R a i)
    (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) (hp : 0 ≤ H)
    (cert : Witnesses R w H) :
    ∃ i a, 0 < R a i ∧ u i * R a i ≤ H * total (R a) u := by
  classical
  obtain ⟨i,_,h⟩ := univ.exists_min_image (fun j => u j / w j) univ_nonempty
  obtain ⟨a,hit,ha⟩ := cert i
  have bound (k : ι) : u i * w k ≤ u k * w i :=
    (div_le_div_iff₀ (hw i) (hw k)).mp (h k (mem_univ k))
  have cmp := compare_total (hr a) bound
  refine ⟨i,a,hit,?_⟩
  apply le_of_mul_le_mul_left _ (hw i)
  calc
    _ = u i * (w i * R a i) := by ring
    _ ≤ u i * (H * total (R a) w) := mul_le_mul_of_nonneg_left ha (hu i).le
    _ = H * (u i * total (R a) w) := by ring
    _ ≤ H * (w i * total (R a) u) := mul_le_mul_of_nonneg_left cmp hp
    _ = _ := by ring

/-- The same witnessed ceiling bounds the floor of every positive scaling. -/
theorem no_better (hr : ∀ a i, 0 ≤ R a i)
    (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) (hp : 0 ≤ H)
    (cert : Witnesses R w H) (floor : Floor R u L) : L ≤ H := by
  obtain ⟨i,a,hi,h⟩ := upper hr hw hu hp cert
  exact le_of_mul_le_mul_right ((floor a i hi).trans h) (total_pos hu (hr a) hi)

/-- An exact solution is certified by one equality in each label. -/
theorem optimal (hr : ∀ a i, 0 ≤ R a i) (hw : ∀ i, 0 < w i) (hp : 0 ≤ H)
    (candidate : Floor R w H) (cert : Witnesses R w H) :
    Floor R w H ∧ ∀ v : ι → ℝ, (∀ i, 0 < v i) → ∀ x, Floor R v x → x ≤ H := by
  exact ⟨candidate,fun _ hv _ hf => no_better hr hw hv hp cert hf⟩

/-- Neighbouring column differences eliminate the arbitrary common part. -/
theorem oscillation {A B u v w t s z : ℝ} (hv : v ≠ 0)
    (ha : A * v + u / t = w) (hb : B * v + z / s = w) :
    A - B = (z/s - u/t) / v := by
  rw [eq_div_iff hv]
  linarith only [ha,hb]

/-- A nonzero test input or a restored coordinate forces the sign. -/
theorem swap_sign {a b c v : ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    (zero : a = 0 → v = 0) (swap : |v - b / c| ≤ a * b / c) :
    0 < a * b * c := by
  have ha : a ≠ 0 := by
    intro h
    rw [zero h,h,zero_mul,zero_div,zero_sub,abs_neg] at swap
    exact (not_le_of_gt (abs_pos.mpr (div_ne_zero hb hc))) swap
  have ht := lt_of_le_of_ne ((abs_nonneg _).trans swap) (Ne.symm (div_ne_zero (mul_ne_zero ha hb) hc))
  simpa only [div_eq_mul_inv, pow_two, mul_assoc, inv_mul_cancel_left₀ hc] using
    mul_pos ht (sq_pos_of_ne_zero hc)

/-- Convexity on an interval of the angle cost (a ratio of affine functions).
The numerator increases and the positive denominator decreases. -/
theorem chord {a b c d s t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < d) (hdc : d ≤ c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s*a+t*b)/(s*c+t*d) ≤ s*(a/c) + t*(b/d) := by
  have hc := hd.trans_le hdc
  have den : 0 < s*c+t*d := calc
    0 < d := hd
    _ = s*d+t*d := by rw [← add_mul,hst,one_mul]
    _ ≤ s*c+t*d := add_le_add (mul_le_mul_of_nonneg_left hdc hs) le_rfl
  have rel : 0 ≤ b*c-a*d := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left hdc ha).trans (mul_le_mul_of_nonneg_right hab hc.le))
  have h := mul_nonneg (mul_nonneg (mul_nonneg hs ht) (sub_nonneg.mpr hdc)) rel
  rw [div_le_iff₀ den]
  apply le_of_mul_le_mul_right _ (mul_pos hc hd)
  calc
    _ = (s*a+t*b)*(s+t)*(c*d) := by rw [hst,mul_one]
    _ ≤ (s*a*d+t*b*c)*(s*c+t*d) := by linarith only [h]
    _ = _ := by field_simp

/-- The weight lost when the height count is truncated. -/
theorem height_cost {r h a b u v y : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hy : 0 < y) (hbig : r * h^2 * y < u)
    (hv : 0 ≤ v)
    (hcount : u ≤ 2 * h * b) (hmass : v ≤ 2 * r * a) :
    v * u ≤ 8 * a * b^2 / y := by
  apply (le_div_iff₀ hy).mpr
  have hpos : 0 < r*h^2 ∨ r*h^2 = 0 :=
    (lt_or_eq_of_le (mul_nonneg hr (sq_nonneg h))).imp_right Eq.symm
  rcases hpos with hp | hz
  · apply le_of_mul_le_mul_left _ hp
    have hk : u^2 ≤ (2*h*b)^2 := pow_le_pow_left₀ hu hcount _
    calc
      _ = v * u * (r*h^2*y) := by ring
      _ ≤ v * u * u := mul_le_mul_of_nonneg_left hbig.le (mul_nonneg hv hu)
      _ = v * u^2 := by ring
      _ ≤ (2*r*a) * ((2*h*b)^2) :=
          mul_le_mul hmass hk (sq_nonneg _) (by positivity)
      _ = _ := by ring
  · rcases mul_eq_zero.mp hz with hz' | hz'
    · rw [hz'] at hmass
      have hzero : v = 0 := le_antisymm (by simpa using hmass) hv
      rw [hzero,zero_mul,zero_mul]
      positivity
    · have hzero : h = 0 := by nlinarith
      rw [hzero] at hcount
      simp only [mul_zero,zero_mul] at hcount
      have : u = 0 := le_antisymm hcount hu
      rw [this,mul_zero,zero_mul]
      positivity

/-- Buffer between the limiting interval costs and the positive order tests. -/
theorem margin {C D t : ℝ} (limit : C + 1/18 ≤ D) (ht : t ≤ 40) :
    C + t * (2/4095) < D - 1/50 := by
  linarith only [limit,ht]

#print axioms height_cost
#print axioms margin
#print axioms total_pos
#print axioms compare_total
#print axioms upper
#print axioms no_better
#print axioms optimal
#print axioms oscillation
#print axioms swap_sign
#print axioms chord

end CriticalFrames.Weights
