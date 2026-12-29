import MeanExchange

/-! Weighted angular estimates in the proof of the power bound.
A plane has positive masses w_j = δ_j a_j. The symmetric kernel K
vanishes on the diagonal in the application, but no diagonal condition
is needed. Its δ-weighted row sums are bounded by L.
-/

noncomputable section
open Finset
namespace CriticalFrames.Angular

variable {ι : Type} (S : Finset ι) (u a : ι → ℝ) {L : ℝ}

theorem square_mean (hL : 0 < L) (hu : ∀ i ∈ S, 0 ≤ u i)
    (mass : (∑ i ∈ S, u i) ≤ L) :
    (∑ i ∈ S, u i * a i)^2 ≤ L * ∑ i ∈ S, u i * a i^2 := by
  let t := ∑ i ∈ S, u i * a i
  have term (i : ι) (hi : i ∈ S) :
      (2*L*t) * (u i * a i) - t^2 * u i ≤ L^2 * (u i * a i^2) := by
    linarith only [mul_nonneg (hu i hi) (sq_nonneg (L*a i-t))]
  have h := sum_le_sum term
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  change (2*L*t)*t - t^2*(∑ i ∈ S, u i) ≤ _ at h
  change t^2 ≤ _
  apply le_of_mul_le_mul_left _ hL
  linarith only [h,mul_le_mul_of_nonneg_left mass (sq_nonneg t)]

theorem cube_mean (hL : 0 < L) (hu : ∀ i ∈ S, 0 ≤ u i)
    (ha : ∀ i ∈ S, 0 ≤ a i) (mass : (∑ i ∈ S, u i) ≤ L) :
    (∑ i ∈ S, u i * a i)^3 ≤ L^2 * ∑ i ∈ S, u i * a i^3 := by
  let t := ∑ i ∈ S, u i * a i
  have ht : 0 ≤ t := sum_nonneg (fun i hi => mul_nonneg (hu i hi) (ha i hi))
  have term (i : ι) (hi : i ∈ S) :
      (3*L*t^2) * (u i * a i) - (2*t^3)*u i ≤ L^3 * (u i * a i^3) := by
    have pos : 0 ≤ L*a i + 2*t := add_nonneg (mul_nonneg hL.le (ha i hi))
      (mul_nonneg (by norm_num) ht)
    linarith only [mul_nonneg (mul_nonneg (hu i hi) (sq_nonneg (L*a i-t))) pos]
  have h := sum_le_sum term
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  change (3*L*t^2)*t - (2*t^3)*(∑ i ∈ S, u i) ≤ _ at h
  change t^3 ≤ _
  apply le_of_mul_le_mul_left _ hL
  linarith only [h,mul_le_mul_of_nonneg_left mass (pow_nonneg ht 3)]

variable (w δ : ι → ℝ) (K : ι → ι → ℝ)

def potential (w : ι → ℝ) (K : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ S, K i j * w j

/-- Symmetry moves the last potential back to the label carrying the power. -/
theorem weighted_transfer (hL : 0 < L) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hd : ∀ i ∈ S, 0 ≤ δ i) (hw : ∀ i ∈ S, w i = δ i * a i)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hs : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (mass : ∀ i ∈ S, (∑ j ∈ S, K i j * δ j) ≤ L)
    (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (∑ i ∈ S, w i * potential S w K i ^ (q+1)) ≤
      L^q * (∑ i ∈ S, w i * a i ^ q * potential S w K i) := by
  have row (i : ι) (hi : i ∈ S) :
      potential S w K i ^ (q+1) ≤ L^q * ∑ j ∈ S, K i j * (w j * a j ^ q) := by
    let b := fun j => K i j * δ j
    have hb : ∀ j ∈ S, 0 ≤ b j := fun j hj => mul_nonneg (hn i hi j hj) (hd j hj)
    have e : potential S w K i = ∑ j ∈ S, b j * a j := by
      refine sum_congr rfl ?_
      intro j hj
      rw [hw j hj]
      unfold b
      ring
    have f : (∑ j ∈ S, K i j * (w j * a j ^ q)) = ∑ j ∈ S, b j * a j ^ (q+1) := by
      refine sum_congr rfl ?_
      intro j hj
      rw [hw j hj,pow_succ]
      unfold b
      ring
    rw [e,f]
    rcases hq with rfl | rfl
    · simpa using square_mean S b a hL hb (mass i hi)
    · simpa using cube_mean S b a hL hb ha (mass i hi)
  calc
    _ ≤ ∑ i ∈ S, w i * (L^q * ∑ j ∈ S, K i j * (w j * a j ^ q)) := by
      apply sum_le_sum
      intro i hi
      have pos : 0 ≤ w i := by rw [hw i hi]; exact mul_nonneg (hd i hi) (ha i hi)
      exact mul_le_mul_of_nonneg_left (row i hi) pos
    _ = ∑ i ∈ S, ∑ j ∈ S, L^q * (w j * a j ^ q * (K j i * w i)) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [mul_sum,mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      rw [hs i hi j hj]
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [potential,mul_sum]

#print axioms square_mean
#print axioms cube_mean
#print axioms weighted_transfer


/-- The exact contribution of a completion to the symmetric potential. -/
theorem symmetric_term {c r x y z D : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hy : 0 < y)
    (hz : 0 < z) (hd : 0 < D) :
    (c/r*(x/D)*(y/D)/(z/D)) * (1/(c*(y/D))) = (x/z)/r := by
  field_simp
  ring

/-- Transfer the next moment. The two measure identities and
conditional coefficient estimate are inputs. Each target set J
has weight ρ J. On deleting a row it is reweighted by T J. -/
theorem next_moment {α β ι : Type} (planes : Finset α) (sets : Finset β)
    (sites : α → Finset ι) (μ : α → ℝ) (ρ T : β → ℝ)
    (w δ a : α → ι → ℝ) (K : α → ι → ι → ℝ)
    (q : ℕ) (hq : q = 1 ∨ q = 2) {R L C : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hp : ∀ H ∈ planes, 0 ≤ μ H)
    (ha : ∀ H ∈ planes, ∀ i ∈ sites H, 0 ≤ a H i)
    (hd : ∀ H ∈ planes, ∀ i ∈ sites H, 0 ≤ δ H i)
    (hw : ∀ H ∈ planes, ∀ i ∈ sites H, w H i = δ H i * a H i)
    (hn : ∀ H ∈ planes, ∀ i ∈ sites H, ∀ j ∈ sites H, 0 ≤ K H i j)
    (hs : ∀ H ∈ planes, ∀ i ∈ sites H, ∀ j ∈ sites H, K H i j = K H j i)
    (mass : ∀ H ∈ planes, ∀ i ∈ sites H, (∑ j ∈ sites H, K H i j * δ H j) ≤ L)
    (cover : (∑ H ∈ planes, μ H * ∑ i ∈ sites H,
        w H i * potential (sites H) (w H) (K H) i ^ (q+1))
        = R * ∑ J ∈ sets, ρ J * T J ^ (q+1))
    (cost : (∑ H ∈ planes, μ H * ∑ i ∈ sites H,
        w H i * a H i ^ q * potential (sites H) (w H) (K H) i)
        ≤ R*C * ∑ J ∈ sets, ρ J * T J)
    (nonzero : 0 < ∑ J ∈ sets, ρ J * T J) :
    (∑ J ∈ sets, ρ J * T J ^ (q+1)) / (∑ J ∈ sets, ρ J * T J) ≤ L^q * C := by
  apply (div_le_iff₀ nonzero).2
  apply le_of_mul_le_mul_left _ hR
  rw [← cover]
  have core := sum_le_sum (s := planes) (fun H hH =>
    mul_le_mul_of_nonneg_left
      (weighted_transfer (sites H) (a H) (w H) (δ H) (K H) hL
        (ha H hH) (hd H hH) (hw H hH) (hn H hH) (hs H hH) (mass H hH) q hq)
      (hp H hH))
  refine core.trans ?_
  have clean (H : α) (x : ℝ) : μ H * (L^q * x) = L^q * (μ H * x) := mul_left_comm _ _ _
  simp_rw [clean]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left cost (pow_nonneg hL.le q)).trans ?_
  exact le_of_eq (by ring)

/-- The two inequalities on positive excess after moving a direction. -/
theorem move_upper {u v e C b h : ℝ} (hc : 0 < C)
    (control : v ≤ C*u + e) (slack : C*b + e ≤ h) :
    max (v-h) 0 ≤ C * max (u-b) 0 := by
  apply max_le
  · exact le_trans (by linarith only [control,slack] : v-h ≤ C*(u-b))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le)
  · exact mul_nonneg hc.le (le_max_right _ _)

theorem move_lower {u v e C b h : ℝ} (hc : 0 < C)
    (control : u/C - e ≤ v) (slack : h + e ≤ b/C) :
    max (u-b) 0 / C ≤ max (v-h) 0 := by
  apply (div_le_iff₀ hc).2
  apply max_le
  · apply (div_le_iff₀ hc).1
    rw [sub_div]
    exact le_trans (by linarith only [control,slack] : u/C - b/C ≤ v-h)
      (le_max_left _ _)
  · exact mul_nonneg (le_max_right _ _) hc.le

/-- The first crossing forces a discrepancy, including the initial
comparison when the lower count is zero. -/
theorem crossing {a b low high C V : ℝ} (hc : 0 < C)
    (hi : b*V/C^2 ≤ high) (lo : low ≤ C^2 * (a*V)) (pos : 0 ≤ V)
    (step : 2*C^4*a ≤ b) : b*V/(2*C^2) ≤ high-low := by
  have c2 : 0 < C^2 := pow_pos hc _
  have c3 : 0 < 2*C^2 := by positivity
  apply (div_le_iff₀ c3).mpr
  have upper := (div_le_iff₀ c2).mp hi
  linarith only [upper,mul_le_mul_of_nonneg_left lo c2.le,mul_le_mul_of_nonneg_right step pos]

#print axioms symmetric_term
#print axioms next_moment
#print axioms move_upper
#print axioms move_lower
#print axioms crossing
end CriticalFrames.Angular
