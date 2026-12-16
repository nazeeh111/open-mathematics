import GTZ.Classes
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
The least Gram eigenvalue is the minimum of the Rayleigh quotient on
the Euclidean unit sphere. A split orders both a triple and its complement.
Taking the maximum over these orderings allows repeated values.
-/
noncomputable section
namespace GTZ
open Matrix

/-- On a unit vector the Rayleigh quotient of Aᵀ A is the energy of A x. -/
def leastGram (A : Mat) : ℝ :=
  sInf ((fun x => energy (A *ᵥ x)) '' {x : V | energy x = 1})

/-- The best least Gram eigenvalue over all choices of three rows. -/
def m (U : Rows) : ℝ :=
  sSup (Set.range fun σ : Split => leastGram (topRows U σ))

private theorem continuous_energy : Continuous energy := by
  unfold energy dotProduct
  exact continuous_finset_sum _ fun i _ =>
    (continuous_apply i).mul (continuous_apply i)

private theorem compact_unit : IsCompact {x : V | energy x = 1} := by
  refine (isCompact_Icc (a := fun _ : Fin 3 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_eq continuous_energy continuous_const) ?_
  intro x hx
  change energy x = 1 at hx
  have h (i : Fin 3) : -1 ≤ x i ∧ x i ≤ 1 := by
    have hi : x i * x i ≤ energy x :=
      Finset.single_le_sum (f := fun j => x j * x j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact abs_le.mp (abs_le_of_sq_le_sq (by rw [one_pow,sq]; exact hi.trans_eq hx) zero_le_one)
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem leastGram_isLeast (A : Mat) :
    IsLeast ((fun x => energy (A *ᵥ x)) '' {x : V | energy x = 1}) (leastGram A) := by
  have ne : {x : V | energy x = 1}.Nonempty :=
    ⟨![1,0,0], by simp [energy,dotProduct,Fin.sum_univ_three]⟩
  have hc : Continuous (fun x : V => A *ᵥ x) := by
    unfold mulVec dotProduct
    exact continuous_pi fun i => continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_apply j)
  obtain ⟨v,hv⟩ := (compact_unit.image (continuous_energy.comp hc)).exists_isLeast (ne.image _)
  unfold leastGram
  exact hv.csInf_eq.symm ▸ hv

theorem leastGram_attained (A : Mat) :
    ∃ x : V, energy x = 1 ∧ energy (A *ᵥ x) = leastGram A :=
  (leastGram_isLeast A).1

theorem m_isGreatest (U : Rows) :
    IsGreatest (Set.range fun σ : Split => leastGram (topRows U σ)) (m U) := by
  haveI : Nonempty Split := ⟨Sharp.top⟩
  obtain ⟨v,hv⟩ := (Set.finite_range (fun σ : Split => leastGram (topRows U σ))).isCompact
    |>.exists_isGreatest (Set.range_nonempty _)
  unfold m
  exact hv.csSup_eq.symm ▸ hv

/-- Every injection of three row labels extends to a split. -/
theorem m_isGreatest_selection (U : Rows) :
    IsGreatest (Set.range fun f : Fin 3 ↪ Fin 6 => leastGram (U.submatrix f id)) (m U) := by
  constructor
  · obtain ⟨σ,hσ⟩ := (m_isGreatest U).1
    exact ⟨select σ,hσ⟩
  · rintro _ ⟨f,rfl⟩
    obtain ⟨σ,hσ⟩ := complete_split f f.injective
    have h : U.submatrix f id = topRows U σ := Matrix.ext fun i j => by
      simp only [topRows,submatrix_apply,hσ]
    exact (m_isGreatest U).2 ⟨σ,congrArg leastGram h.symm⟩

private theorem scale_energy (r : ℝ) (x : V) : energy (r • x) = r^2 * energy x := by
  simp only [energy,smul_dotProduct,dotProduct_smul,smul_eq_mul,sq,mul_assoc]

/-- A unit minimizer gives the best constant on the entire vector space. -/
theorem leastGram_mul_le (A : Mat) (x : V) :
    leastGram A * energy x ≤ energy (A *ᵥ x) := by
  by_cases hz : x = 0
  · simp [hz,energy]
  have hp := energy_pos hz
  let r := Real.sqrt (energy x)⁻¹
  have hr : r^2 = (energy x)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hp.le)
  have hu : energy (r • x) = 1 := by rw [scale_energy,hr,inv_mul_cancel₀ hp.ne']
  have h : leastGram A ≤ energy (A *ᵥ (r • x)) :=
    (leastGram_isLeast A).2 ⟨r • x,hu,rfl⟩
  rw [mulVec_smul,scale_energy,hr,inv_mul_eq_div] at h
  exact (le_div_iff₀ hp).mp h

private theorem unit_ne_zero {x : V} (h : energy x = 1) : x ≠ 0 := by
  rintro rfl
  simp [energy] at h

private theorem shift_energy (x y : V) (t : ℝ) :
    energy (t • x + y) = t^2 * energy x + 2*t * (y ⬝ᵥ x) + energy y := by
  simp only [energy,dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm x y]
  ring

/-- At a unit minimum, adding any multiple of the minimizing vector to
the eigenvector residual must preserve the lower bound. The quadratic
term cancels, so a nonzero residual would give an unbounded linear term. -/
private theorem gram_minimizer (A : Mat) {x : V} (hx : energy x = 1)
    (he : energy (A *ᵥ x) = leastGram A) :
    (Aᵀ * A) *ᵥ x = leastGram A • x := by
  let y := (Aᵀ * A) *ᵥ x - leastGram A • x
  apply sub_eq_zero.mp
  change y = 0
  by_contra hy
  have hp := energy_pos hy
  have hc : energy y = (A *ᵥ y) ⬝ᵥ (A *ᵥ x) - leastGram A * (y ⬝ᵥ x) := by
    change y ⬝ᵥ ((Aᵀ * A) *ᵥ x - leastGram A • x) = _
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,← mulVec_mulVec,
      dotProduct_mulVec y Aᵀ,vecMul_transpose]
  let t := (-1 - energy (A *ᵥ y) + leastGram A * energy y) / (2 * energy y)
  have ht : t * (2 * energy y) = -1 - energy (A *ᵥ y) + leastGram A * energy y :=
    div_mul_cancel₀ _ (mul_pos zero_lt_two hp).ne'
  have hb := leastGram_mul_le A (t • x + y)
  rw [mulVec_add,mulVec_smul,shift_energy,shift_energy,hx,he] at hb
  linarith only [hb,ht,congrArg (fun a => t * (2 * a)) hc]

/-- The variational definition gives exactly the least real eigenvalue of Aᵀ A. -/
theorem leastGram_isLeast_eigenvalue (A : Mat) :
    IsLeast {r : ℝ | ∃ x : V, x ≠ 0 ∧ (Aᵀ * A) *ᵥ x = r • x} (leastGram A) := by
  constructor
  · obtain ⟨x,hx,he⟩ := leastGram_attained A
    exact ⟨x,unit_ne_zero hx,gram_minimizer A hx he⟩
  · rintro r ⟨x,hx,h⟩
    apply (mul_le_mul_iff_of_pos_right (energy_pos hx)).mp
    calc
      _ ≤ energy (A *ᵥ x) := leastGram_mul_le A x
      _ = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
        rw [← mulVec_mulVec,dotProduct_mulVec x Aᵀ,vecMul_transpose]
        rfl
      _ = r * energy x := by rw [h,dotProduct_smul,smul_eq_mul]; rfl

theorem le_leastGram_iff (A : Mat) :
    1 / 6 ≤ leastGram A ↔ ∀ x : V, energy x ≤ 6 * energy (A *ᵥ x) := by
  constructor
  · intro h x
    have h' := (mul_le_mul_of_nonneg_right h (energy_nonneg x)).trans (leastGram_mul_le A x)
    linarith only [h']
  · intro h
    obtain ⟨x,hx,he⟩ := leastGram_attained A
    linarith only [h x,hx,he]

theorem lt_leastGram_iff (A : Mat) :
    1 / 6 < leastGram A ↔ ∀ x : V, x ≠ 0 → energy x < 6 * energy (A *ᵥ x) := by
  constructor
  · intro h x hx
    have h' := (mul_lt_mul_of_pos_right h (energy_pos hx)).trans_le (leastGram_mul_le A x)
    linarith only [h']
  · intro h
    obtain ⟨x,hx,he⟩ := leastGram_attained A
    linarith only [h x (unit_ne_zero hx),hx,he]

theorem leastGram_eq_iff (U : Rows) (σ : Split) :
    leastGram (topRows U σ) = 1 / 6 ↔ Tight U σ := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := leastGram_attained (topRows U σ)
    exact ⟨(le_leastGram_iff _).mp h.ge,x,unit_ne_zero hx,by linarith only [h,hx,he]⟩
  · rintro ⟨h,x,hx,he⟩
    apply le_antisymm _ ((le_leastGram_iff _).mpr h)
    exact le_of_not_gt fun hl => ((lt_leastGram_iff _).mp hl x hx).ne he

theorem le_m_iff (U : Rows) : 1 / 6 ≤ m U ↔ Bound U := by
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := (m_isGreatest U).1
    exact ⟨σ,(le_leastGram_iff _).mp (h.trans_eq hσ.symm)⟩
  · rintro ⟨σ,hσ⟩
    exact ((le_leastGram_iff _).mpr hσ).trans ((m_isGreatest U).2 ⟨σ,rfl⟩)

theorem lt_m_iff (U : Rows) : 1 / 6 < m U ↔ Strict U := by
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := (m_isGreatest U).1
    exact ⟨σ,(lt_leastGram_iff _).mp (h.trans_eq hσ.symm)⟩
  · rintro ⟨σ,hσ⟩
    exact ((lt_leastGram_iff _).mpr hσ).trans_le ((m_isGreatest U).2 ⟨σ,rfl⟩)

theorem m_le_iff (U : Rows) : m U ≤ 1 / 6 ↔ ¬ Strict U :=
  not_lt.symm.trans (lt_m_iff U).not

theorem m_eq_iff (U : Rows) : m U = 1 / 6 ↔ Bound U ∧ ¬ Strict U := by
  rw [← le_m_iff,← m_le_iff,and_comm,le_antisymm_iff]

end GTZ
