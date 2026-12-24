import Cubic.RateUpper

/-! In the rank-one case the normalized benchmark is exactly one. -/
noncomputable section
namespace Cubic.Rate
open Finset Stability

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {H W : Matrix S S ℝ} {a : S → ℝ} {c : ℝ} {E : Edges V}

theorem range (h : Normal W (fun i => a i ^ 3))
    (hc : 0 < c) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i j, H i j = c * a i * a j * W i j) :
    1 ≤ kappa H ∧ kappa H ≤ 16 := by
  rw [(scalar_id h hc ha hf).2]
  exact ⟨one_le_K h,(K_bounds h).1⟩

omit [DecidableEq S] in
theorem strict (h : Normal W (fun i => a i ^ 3))
    (hc : 0 < c) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i j, H i j = c * a i * a j * W i j)
    (hv : Varies W (fun i => a i ^ 3)) : 1 < kappa H := by
  rw [(scalar_id h hc ha hf).2]
  exact (wheel_strict_of_upper h hv (envelope_le h)).1

omit [DecidableEq S] in
theorem constant_benchmark (h : Normal W (fun i => a i ^ 3))
    (hc : 0 < c) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i j, H i j = c * a i * a j * W i j)
    (hn : ¬ Varies W (fun i => a i ^ 3)) : kappa H = 1 := by
  have h₀ : ∀ i j, H i j = c * a i * a j :=
    Classical.byContradiction fun hx => hn (varies_of_nonfactor ha hf hx)
  let W₀ : Matrix S S ℝ := Matrix.of fun _ _ => 1
  have hf₀ : ∀ i j, H i j = c * a i * a j * W₀ i j :=
    fun i j => (h₀ i j).trans (mul_one _).symm
  have hk : K W₀ (fun i => a i ^ 3) = 1 := by
    have eq := (Fintype.prod_sum (fun (_ : Fin 3) (i : S) => a i ^ 3)).symm
    simp only [K,bic,W₀,Matrix.of_apply,prod_const_one,mul_one,h.prob,one_pow,eq]
  rw [kappa,(scalar_id h hc ha hf).1,Z_K33,K_scale hf₀,hk,mul_one,div_self (pow_ne_zero 9 hc.ne')]

theorem equality_forces_one (h : Normal W (fun i => a i ^ 3))
    (hc : 0 < c) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i j, H i j = c * a i * a j * W i j)
    (hs : ∀ i j, H i j = H j i) (he : E.Simple) (h3 : E.CubicGraph)
    (hout : outsideCount E ≠ 0) (heq : Z E H ^ 6 = Z K33 H ^ Fintype.card V) :
    kappa H = 1 := by
  apply constant_benchmark h hc ha hf
  intro hv
  obtain ⟨b,hb,hl,hw⟩ := wheel_exponent h hv
  obtain ⟨hd,hd'⟩ := rate_range h hv hl
  have hz := original_stability h hc hf hv hb hl hw he h3
  exact hout ((equality_criterion he hs hd hd' (benchmark_pos h hc hf) hz).mp heq)

end Cubic.Rate
