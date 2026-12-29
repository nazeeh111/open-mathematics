import Duals

/-! Real scalar steps in lifting unsigned minors. -/

noncomputable section
namespace CriticalFrames.Unsigned

/-- Both direct and reciprocal coordinates cannot be almost additive. -/
theorem no_reciprocal_sum {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (direct : |u - v - w| ≤ |u| / 2)
    (inverse : |u⁻¹ - v⁻¹ - w⁻¹| ≤ |u⁻¹| / 2) : False := by
  have ratio {x y z : ℝ} (hx : x ≠ 0) (h : |x - y - z| ≤ |x| / 2) :
      1/2 ≤ (y+z)/x ∧ (y+z)/x ≤ 3/2 := by
    have e : |1 - (y+z)/x| ≤ 1/2 := by
      have r : 1-(y+z)/x=(x-y-z)/x := by field_simp; ring
      rw [r, abs_div]
      exact (div_le_iff₀ (abs_pos.mpr hx)).2 (by linarith)
    obtain ⟨a,b⟩ := abs_le.mp e
    constructor <;> linarith
  obtain ⟨a,b⟩ := ratio hu direct
  obtain ⟨c,d⟩ := ratio (inv_ne_zero hu) inverse
  let t := (v+w)/u * ((v⁻¹+w⁻¹)/u⁻¹)
  have hp : 0 < t := mul_pos (by linarith) (by linarith)
  have hl : t < 4 :=
    lt_of_le_of_lt (mul_le_mul b d (by linarith) (by norm_num)) (by norm_num)
  have h : t*(t-4) = ((v^2-w^2)/(v*w))^2 := by
    unfold t
    field_simp
    ring
  have nonneg : 0 ≤ t*(t-4) := by rw [h]; exact sq_nonneg _
  exact (not_lt_of_ge nonneg) (mul_neg_of_pos_of_neg hp (by linarith))

/-- After an overall sign, only one cancellation can be small. -/
theorem force_sum {u v w a b e : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hu : e < |u|) (hv : e < |v|) (hw : e < |w|)
    (h : |(u-v) + a*(u-w) + b*(v+w)| ≤ 2*e) :
    |u-v-w| ≤ e := by
  have half {x : ℝ} (hx : |2*x| ≤ 2*e) : |x| ≤ e := by
    rw [abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)] at hx
    linarith
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb] at h
  · rw [show (u-v) + 1*(u-w) + 1*(v+w) = 2*u by ring] at h
    exact (not_le_of_gt hu (half h)).elim
  · rw [show (u-v) + 1*(u-w) + -1*(v+w) = 2*(u-v-w) by ring] at h
    exact half h
  · rw [show (u-v) + -1*(u-w) + 1*(v+w) = 2*w by ring] at h
    exact (not_le_of_gt hw (half h)).elim
  · rw [show (u-v) + -1*(u-w) + -1*(v+w) = -(2*v) by ring, abs_neg] at h
    exact (not_le_of_gt hv (half h)).elim

def Signed (u v w e : ℝ) : Prop :=
  ∃ a b : ℝ, (a=1 ∨ a= -1) ∧ (b=1 ∨ b= -1) ∧
       |(u-v) + a*(u-w) + b*(v+w)| ≤ 2*e

/-- The direct and reciprocal tests rule out the negative product. -/
theorem five_label {K e u v w : ℝ} (hk : 0 < K) (he : 2 * e ≤ 1/K)
    (hu : 1/K ≤ |u|) (hv : 1/K ≤ |v|) (hw : 1/K ≤ |w|)
    (hu' : |u| ≤ K) (hv' : |v| ≤ K) (hw' : |w| ≤ K)
    (h : Signed u v w e) (q : Signed u⁻¹ v⁻¹ w⁻¹ e) : False := by
  have hi : (0:ℝ) < 1/K := by positivity
  have r : e < 1/K := by linarith
  have low {x : ℝ} (l : 1/K ≤ |x|) (g : |x| ≤ K) : 1/K ≤ |x⁻¹| := by
    rw [abs_inv,← one_div]
    exact one_div_le_one_div_of_le (lt_of_lt_of_le hi l) g
  have z := low hu hu'
  obtain ⟨a,b,ha,hb,h0⟩ := h
  obtain ⟨c,d,hc,hd,q0⟩ := q
  apply no_reciprocal_sum (abs_pos.mp (hi.trans_le hu)) (abs_pos.mp (hi.trans_le hv))
    (abs_pos.mp (hi.trans_le hw))
  · exact (force_sum ha hb (r.trans_le hu) (r.trans_le hv) (r.trans_le hw) h0).trans
      (by linarith)
  · exact (force_sum hc hd (r.trans_le z) (r.trans_le (low hv hv'))
      (r.trans_le (low hw hw')) q0).trans (by linarith)

/-- The truth value marks a negative rectangle product. -/
theorem rectangle_gluing {ι κ : Type} (s : ι → ι → κ → κ → Bool)
    (a : ι) (b : κ)
    (row : ∀ i j k l, s i j k l = xor (s i a k l) (s j a k l))
    (col : ∀ i j k l, s i j k l = xor (s i j k b) (s i j l b)) :
    ∃ c : ι → κ → Bool, ∀ i j k l,
       s i j k l = xor (xor (c i k) (c i l)) (xor (c j k) (c j l)) := by
  exact ⟨fun i k => s i a k b, fun i j k l => by
    rw [row i j k l,col i a k l,col j a k l]⟩

#print axioms no_reciprocal_sum
#print axioms force_sum
#print axioms five_label
#print axioms rectangle_gluing
end CriticalFrames.Unsigned
