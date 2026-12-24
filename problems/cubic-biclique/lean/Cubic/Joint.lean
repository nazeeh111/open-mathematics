import Cubic.LowerPairBasic
import Cubic.Strict

/-! The same-side joint kernel of the biclique. Its positive-mass
diagonal triples remember every column visible to the measure. -/

noncomputable section
namespace Cubic.Stability
open Finset Pair
variable {S : Type*} [Fintype S] {W : Matrix S S ℝ} {μ : S → ℝ}

/-- The contribution with two same-side vertices fixed to x and y,
leaving out the two masses already chosen. -/
noncomputable def joint (W : Matrix S S ℝ) (μ : S → ℝ) (x y : S) :=
  bic W (tilt W (tilt W μ x) y) μ 3 1

theorem joint_nonneg (h : Normal W μ) (x y : S) : 0 ≤ joint W μ x y :=
  bic_nonneg h.nonneg (tilt_nonneg h.nonneg (tilt_nonneg h.nonneg h.mass x) y) h.mass _ _

theorem joint_mean (h : Normal W μ) (x : S) :
    ∑ y, μ y * joint W μ x y = outer W μ x :=
  (bic_succ_right h.symm (tilt W μ x) μ 3 1).symm

private noncomputable def feature (W : Matrix S S ℝ) (x : S) (v : Fin 3 → S) :=
  ∏ k, W x (v k)

private noncomputable def coeff (W : Matrix S S ℝ) (μ : S → ℝ) (v : Fin 3 → S) :=
  (∏ k, μ (v k)) * ∑ z, μ z * ∏ k, W (v k) z

private theorem coeff_nn (h : Normal W μ) (v : Fin 3 → S) : 0 ≤ coeff W μ v :=
  mul_nonneg (prod_nonneg fun _ _ => h.mass _)
    (sum_nonneg fun _ _ => mul_nonneg (h.mass _) (prod_nonneg fun _ _ => h.nonneg _ _))

private theorem support (h : Normal W μ) (x : S) : ∃ i, 0 < μ i ∧ 0 < W x i := by
  by_contra! hn
  have hz : ∑ i, μ i * W x i = 0 := by
    apply sum_eq_zero
    intro i _
    rcases (h.mass i).eq_or_lt with e | e
    · rw [← e,zero_mul]
    · rw [le_antisymm (hn i e) (h.nonneg x i),mul_zero]
  exact one_ne_zero ((h.row x).symm.trans hz)

private theorem coeff_pos (h : Normal W μ) {i : S} (hi : 0 < μ i) :
    0 < coeff W μ (fun _ => i) := by
  obtain ⟨z,hz,hw⟩ := support h i
  exact mul_pos (prod_pos fun _ _ => hi)
    (sum_pos' (fun _ _ => mul_nonneg (h.mass _) (prod_nonneg fun _ _ => h.nonneg _ _))
      ⟨z,mem_univ _,mul_pos hz (prod_pos fun _ _ => hw)⟩)

private theorem gram (W : Matrix S S ℝ) (μ : S → ℝ) (x y : S) :
    joint W μ x y = ∑ v : Fin 3 → S, coeff W μ v * feature W x v * feature W y v := by
  unfold joint bic
  refine sum_congr rfl fun v _ => ?_
  simp only [tilt,prod_mul_distrib,pow_one,coeff,feature]
  ring

theorem joint_diag (h : Normal W μ) (x : S) : 0 < joint W μ x x := by
  obtain ⟨i,hi,hx⟩ := support h x
  rw [gram]
  have hf : 0 < feature W x (fun _ => i) := prod_pos fun _ _ => hx
  simp_rw [mul_assoc, ← pow_two]
  exact sum_pos' (fun v _ => mul_nonneg (coeff_nn h v) (sq_nonneg _))
    ⟨fun _ => i,mem_univ _,mul_pos (coeff_pos h hi) (pow_pos hf 2)⟩

theorem outer_pos (h : Normal W μ) {x : S} (hx : 0 < μ x) : 0 < outer W μ x := by
  rw [← joint_mean h]
  exact sum_pos' (fun y _ => mul_nonneg (h.mass _) (joint_nonneg h x y))
    ⟨x,mem_univ _,mul_pos hx (joint_diag h x)⟩

/-- Independence on the support forces the differences of
appropriately rescaled feature vectors to vanish in squared norm. -/
private theorem diag_relation (h : Normal W μ) (hK : 0 < K W μ)
    (hi : ∀ x y, 0 < μ x → 0 < μ y →
      K W μ * joint W μ x y = outer W μ x * outer W μ y)
    {x y i : S} (hx : 0 < μ x) (hy : 0 < μ y) (hm : 0 < μ i) :
    outer W μ y * W x i ^ 3 = outer W μ x * W y i ^ 3 := by
  let d (v : Fin 3 → S) := outer W μ y * feature W x v - outer W μ x * feature W y v
  have heq : ∑ v, coeff W μ v * d v ^ 2 =
      outer W μ y ^ 2 * joint W μ x x + outer W μ x ^ 2 * joint W μ y y -
        2 * outer W μ x * outer W μ y * joint W μ x y := by
    rw [gram, gram, gram]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    unfold d
    ring
  have hz : ∑ v, coeff W μ v * d v ^ 2 = 0 := by
    apply mul_left_cancel₀ hK.ne'
    rw [heq,mul_zero,mul_sub,mul_add,mul_left_comm (K W μ) (_ ^ 2),hi x x hx hx,
      mul_left_comm (K W μ) (_ ^ 2),hi y y hy hy,mul_left_comm (K W μ),hi x y hx hy]
    ring
  have hz' := (sum_eq_zero_iff_of_nonneg
    (s := univ) (f := fun v => coeff W μ v * d v ^ 2)
    (fun v _ => mul_nonneg (coeff_nn h v) (sq_nonneg _))).mp hz (fun _ => i) (mem_univ _)
  have hd : d (fun _ => i) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz').resolve_left (coeff_pos h hm).ne')
  simpa [d, feature, sub_eq_zero] using hd

private theorem ordered_rows (h : Normal W μ)
    {x y : S} (hle : ∀ i, 0 < μ i → W x i ≤ W y i) :
    ∀ i, 0 < μ i → W x i = W y i := by
  intro i hi
  apply (hle i hi).eq_or_lt.resolve_right
  intro hlt
  have lt : (∑ j, μ j * W x j) < ∑ j, μ j * W y j := by
    refine sum_lt_sum ?_ ⟨i,mem_univ _,mul_lt_mul_of_pos_left hlt hi⟩
    intro j _
    rcases (h.mass j).eq_or_lt with e | e
    · rw [← e, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (hle j e) e.le
  rw [h.row,h.row] at lt
  exact (lt_irrefl _ lt)

theorem dependent (h : Normal W μ) (hK : 0 < K W μ) (hv : Varies W μ) :
    ∃ x y, 0 < μ x ∧ 0 < μ y ∧
      K W μ * joint W μ x y ≠ outer W μ x * outer W μ y := by
  by_contra! hind
  have hxy (x y : S) (hx : 0 < μ x) (hy : 0 < μ y) (hle : outer W μ x ≤ outer W μ y) :
      ∀ i, 0 < μ i → W x i = W y i := by
    apply ordered_rows h
    intro i hi
    apply (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow_le_pow.mp
    apply le_of_mul_le_mul_left _ (outer_pos h hy)
    rw [diag_relation h hK hind hx hy hi]
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (h.nonneg _ _) _)
  obtain ⟨x,i,hx,hi,hw⟩ := hv
  apply hw
  calc
    _ = (∑ y, μ y) * W x i := by rw [h.prob,one_mul]
    _ = ∑ y, μ y * W i y := by
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rcases (h.mass y).eq_or_lt with hy | hy
      · rw [← hy,zero_mul,zero_mul]
      rw [h.symm i y]
      rcases le_total (outer W μ x) (outer W μ y) with e | e
      · rw [hxy x y hx hy e i hi]
      · rw [hxy y x hy hx e i hi]
    _ = 1 := h.row i

end Cubic.Stability
