import Slicing
import Mathlib.Logic.Equiv.Fin.Basic

/-! The Cartesian power is a body in ordinary flattened coordinates.
The amplification hypothesis is on trapping probabilities for all such
bodies, expressed in the same dimension as the original problem. -/
noncomputable section
open MeasureTheory Filter
open scoped Pointwise
namespace Slicing.Trap
variable {d k : ℕ} {A : Set (Point d)}

def flat (d k : ℕ) : (Fin k → Point d) ≃ᵐ Point (d*k) where
  toFun x i := x (finProdFinEquiv.symm i : Fin d × Fin k).2
    (finProdFinEquiv.symm i : Fin d × Fin k).1
  invFun y j i := y (finProdFinEquiv (i,j))
  left_inv := by intro x; ext j i; simp
  right_inv := by intro y; ext i; exact congrArg y (finProdFinEquiv.apply_symm_apply i)
  measurable_toFun := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (finProdFinEquiv.symm i : Fin d × Fin k).1).comp
      (measurable_pi_apply (finProdFinEquiv.symm i : Fin d × Fin k).2)
  measurable_invFun := measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun i =>
    measurable_pi_apply (finProdFinEquiv (i,j))

theorem flat_apply (x : Fin k → Point d) (i : Fin d) (j : Fin k) :
    flat d k x (finProdFinEquiv (i,j)) = x j i := by
  change x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 = x j i
  rw [Equiv.symm_apply_apply]

theorem flat_continuous (d k : ℕ) : Continuous (flat d k) := by
  exact continuous_pi fun i =>
    (continuous_apply (finProdFinEquiv.symm i : Fin d × Fin k).1).comp
      (continuous_apply (finProdFinEquiv.symm i : Fin d × Fin k).2)

theorem flat_preserving (d k : ℕ) :
    MeasurePreserving (flat d k) volume volume where
  measurable := (flat d k).measurable
  map_eq := by
    symm
    apply Measure.pi_eq
    intro s hs
    have he : flat d k ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j : Fin k => Set.univ.pi (fun i : Fin d => s (finProdFinEquiv (i,j)))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h j i; simpa only [flat_apply] using h (finProdFinEquiv (i,j))
      · intro h r
        obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective r
        rw [flat_apply]
        exact h j i
    rw [MeasurableEquiv.map_apply, he, volume_pi_pi]
    simp_rw [volume_pi_pi]
    rw [← (finProdFinEquiv : Fin d × Fin k ≃ Fin (d*k)).prod_comp
      (fun r => volume (s r)), Fintype.prod_prod_type, Finset.prod_comm]

def cart (A : Set (Point d)) (k : ℕ) : Set (Point (d*k)) :=
  flat d k '' allIn k A

theorem volume_cart (A : Set (Point d)) (k : ℕ) :
    volume (cart A k) = volume A ^ k := by
  have h := (flat_preserving d k).map_eq
  calc
    _ = ((volume : Measure (Fin k → Point d)).map (flat d k)) (cart A k) := by rw [h]
    _ = _ := by
      rw [MeasurableEquiv.map_apply, cart, Set.preimage_image_eq _ (flat d k).injective,
        allIn, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem volumeReal_cart (A : Set (Point d)) (k : ℕ) :
    volume.real (cart A k) = volume.real A ^ k := by
  rw [measureReal_def, volume_cart, ENNReal.toReal_pow, measureReal_def]

theorem Body.cartesian (h : Body A) (k : ℕ) : Body (cart A k) where
  compact := (isCompact_univ_pi (fun _ : Fin k => h.compact)).image (flat_continuous d k)
  convex := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, ?_, rfl⟩
    intro i _
    exact h.convex (Set.mem_univ_pi.mp hx i) (Set.mem_univ_pi.mp hy i) ha hb hab
  symmetric := by
    have hh (y : Point (d*k)) (hy : y ∈ cart A k) : -y ∈ cart A k := by
      obtain ⟨x,hx,rfl⟩ := hy
      refine ⟨-x, ?_, rfl⟩
      intro i _
      exact (h.symmetric _).mpr (Set.mem_univ_pi.mp hx i)
    intro y
    exact ⟨fun hy => by simpa only [neg_neg] using hh _ hy, hh y⟩
  positive := by rw [volumeReal_cart]; exact pow_pos h.positive _

theorem Body.uniform_cart (h : Body A) (k : ℕ) :
    MeasurePreserving (flat d k)
      (Measure.pi fun _ : Fin k => ProbabilityTheory.cond volume A)
      (ProbabilityTheory.cond volume (cart A k)) where
  measurable := (flat d k).measurable
  map_eq := by
    have := h.uniform_probability
    have hu : (Measure.pi fun _ : Fin k => ProbabilityTheory.cond volume A) =
        (volume A ^ k)⁻¹ • (volume.restrict (allIn k A)) := by
      apply Measure.pi_eq
      intro s hs
      have he : (Set.univ.pi s ∩ allIn k A) = Set.univ.pi (fun i => s i ∩ A) := by
        ext x
        simp only [Set.mem_inter_iff, allIn, Set.mem_univ_pi, forall_and]
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
        he, volume_pi_pi]
      simp only [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hs _), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
    rw [hu, Measure.map_smul, ProbabilityTheory.cond, volume_cart]
    have he : flat d k ⁻¹' cart A k = allIn k A := Set.preimage_image_eq _ (flat d k).injective
    rw [← he, ← Measure.restrict_map (flat d k).measurable (h.cartesian k).measurable,
      (flat_preserving d k).map_eq]

theorem Body.cart_det (h : Body A) (k : ℕ) :
    (covariance (ProbabilityTheory.cond volume (cart A k))).det =
       (covariance (ProbabilityTheory.cond volume A)).det ^ k := by
  have := h.uniform_probability
  let ν := ProbabilityTheory.cond volume A
  have hz : ∀ i, (∫ x, (1 : ℝ) * (x : Point d) i ∂ν) = 0 := by
    simp only [one_mul]
    exact conditional_mean volume h.symmetric
  have eq := Amplify.second_tensor ν (fun _ => (1:ℝ)) id
    (by simp [ν]) hz k
  have he : Matrix.reindex (finProdFinEquiv : Fin d × Fin k ≃ Fin (d*k)).symm
      finProdFinEquiv.symm (moment (ProbabilityTheory.cond volume (cart A k))) =
      Amplify.tensorSecond ν (fun _ => (1:ℝ)) id k := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      moment, mixedMoment, Matrix.of_apply, id_eq, Amplify.tensorSecond,
      Amplify.tensor, Amplify.iid, Finset.prod_const_one, one_mul]
    rw [← (h.uniform_cart k).integral_comp' (fun y => y (finProdFinEquiv (i,a)) *
      y (finProdFinEquiv (j,b)))]
    simp only [flat_apply, ν]
  change (covariance (conditional volume (cart A k))).det =
    (covariance (conditional volume A)).det ^ k
  rw [conditional_covariance volume (h.cartesian k).symmetric, conditional_covariance volume h.symmetric,
    conditional, ← Matrix.det_reindex_self (finProdFinEquiv : Fin d × Fin k ≃ Fin (d*k)).symm,
    he, eq, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Amplify.second, moment, mixedMoment, id_eq, one_mul, ν, conditional]

theorem Body.cart_gap (h : Body A) (k : ℕ) :
    uniformGap (cart A k) = (k : ℝ) * uniformGap A := by
  have hk := h.cartesian k
  rw [uniformGap, uniformGap, shannon_uniform hk.measurable hk.positive,
    shannon_uniform h.measurable h.positive, volumeReal_cart, h.cart_det,
    Real.log_pow, Real.log_pow, Nat.cast_mul]
  ring

theorem cart_inter_box (A : Set (Point d)) (k : ℕ) :
    cart A k ∩ box (d*k) = cart (A ∩ box d) k := by
  have hb (x : Fin k → Point d) :
      flat d k x ∈ box (d*k) ↔ ∀ j, x j ∈ box d := by
    simp only [box, Set.mem_univ_pi]
    constructor
    · intro h j i; simpa only [flat_apply] using h (finProdFinEquiv (i,j))
    · intro h r
      obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective r
      simpa only [flat_apply] using h j i
  ext y
  obtain ⟨x,rfl⟩ := (flat d k).surjective y
  have mem (S : Set (Fin k → Point d)) : flat d k x ∈ flat d k '' S ↔ x ∈ S := by
    change x ∈ flat d k ⁻¹' (flat d k '' S) ↔ _
    rw [Set.preimage_image_eq _ (flat d k).injective]
  simp only [Set.mem_inter_iff, cart, mem,
    hb, allIn, Set.mem_univ_pi, forall_and]

def ratio (K : Set (Point d)) : ℝ :=
  (detLaw (cube d)).real (allIn d K) /
    (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d+2) K)

/-- A single determinant in dimension d*k obeys an exact ratio law.
There is no independence assumption on blocks of the determinant-biased draw. -/
theorem Body.cart_ratio (h : Body A) (k : ℕ) :
    ratio (cart A k) = ratio A ^ k := by
  have hk := h.cartesian k
  rw [ratio, ratio, cube_trap_ratio_exp hk.measurable hk.symmetric hk.cube_mass_pos,
    cube_trap_ratio_exp h.measurable h.symmetric h.cube_mass_pos, cart_inter_box,
    h.inter_box.cart_gap, ← Real.exp_nat_mul]
  congr 1
  ring

theorem Body.ratio_pos (h : Body A) : 0 < ratio A := by
  rw [ratio, cube_trap_ratio_exp h.measurable h.symmetric h.cube_mass_pos]
  exact Real.exp_pos _

theorem Body.ratio_le_one (h : Body A) :
    ratio A ≤ 1 ↔ (detLaw (cube d)).real (allIn d A) ≤
      (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d+2) A) := by
  have hp : 0 < (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d+2) A) := by
    rw [iid_allIn]
    exact pow_pos h.cube_mass_pos _
  exact div_le_one hp

/-- The log ratio estimate only needs to hold for arbitrarily large
Cartesian powers of the given body. -/
theorem Body.powers_subsequence (h : Body A) (hd : 0 < d) (err : ℕ → ℝ)
    (small : Tendsto (fun n : ℕ => err n / (n : ℝ)) atTop (nhds 0))
    (bound : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ Real.log (ratio (cart A k)) ≤ err (d*k)) :
    (detLaw (cube d)).real (allIn d A) ≤
      (Measure.pi (fun _ : Fin (d + 2) => cube d)).real (allIn (d+2) A) := by
  rw [← h.ratio_le_one, ← Real.log_nonpos_iff h.ratio_pos.le]
  by_contra! hg
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small.eventually
    (gt_mem_nhds (div_pos hg hd')))
  obtain ⟨k,hk,hb⟩ := bound (N+1)
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) hk)
  have hx : N ≤ d*k := le_trans (le_trans (Nat.le_succ _) hk) (Nat.le_mul_of_pos_left k hd)
  have hs : err (d*k) / ((d*k : ℕ) : ℝ) < Real.log (ratio A) / d := hN _ hx
  rw [Nat.cast_mul, div_lt_div_iff₀ (mul_pos hd' hk') hd'] at hs
  rw [h.cart_ratio, Real.log_pow] at hb
  have hl := mul_le_mul_of_nonneg_right hb hd'.le
  nlinarith

/-- A uniform sublinear upper bound for log trapping ratios in positive
dimensions is equivalent to the sharp geometric inequality. -/
theorem sublinear_iff_geometric :
    (∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => err n / (n : ℝ)) atTop (nhds 0) ∧
      ∀ d : ℕ, 0 < d → ∀ K : Set (Point d), Body K → Real.log (ratio K) ≤ err d)
    ↔ (∀ d : ℕ, 0 < d → ∀ K : Set (Point d), Body K → 0 ≤ uniformGap K) := by
  constructor
  · rintro ⟨err,small,bound⟩ d hd
    apply (uniform_iff_trapping d).mpr
    intro K hK
    apply hK.powers_subsequence hd err small
    intro N
    exact ⟨N+1, Nat.le_succ _, bound _ (Nat.mul_pos hd (Nat.succ_pos _)) _ (hK.cartesian _)⟩
  · intro h
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp only [zero_div]
      exact tendsto_const_nhds
    · intro d hd K hK
      exact (Real.log_nonpos_iff hK.ratio_pos.le).mpr
        (hK.ratio_le_one.mpr ((uniform_iff_trapping d).mp (h d hd) K hK))

#print axioms flat_preserving
#print axioms volume_cart
#print axioms Body.cartesian
#print axioms Body.uniform_cart
#print axioms Body.cart_det
#print axioms Body.cart_gap
#print axioms cart_inter_box
#print axioms Body.cart_ratio
#print axioms Body.powers_subsequence
#print axioms sublinear_iff_geometric
end Slicing.Trap
