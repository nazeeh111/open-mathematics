import Cubic.NormCore
import Cubic.Realization
import Cubic.Factor
import Cubic.Unordered

/-! The algebraic form of the theorem, with diagonalization supplied
as data. The spectral theorem instantiates these hypotheses. -/
noncomputable section
namespace Cubic
open Matrix Finset
open scoped Matrix

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {E : Edges V} {H U : Matrix S S ℝ} {d : S → ℝ}

omit [DecidableEq S] in
theorem unique_positive (h : (univ.filter fun i => 0 < d i).card = 1) :
    ∃ k, 0 < d k ∧ ∀ i, i ≠ k → d i ≤ 0 := by
  obtain ⟨k,hk⟩ := card_eq_one.mp h
  refine ⟨k,?_,?_⟩
  · have hm : k ∈ univ.filter (fun i => 0 < d i) := by rw [hk]; exact mem_singleton_self _
    exact (mem_filter.mp hm).2
  · intro i hi
    by_contra! hp
    have hm : i ∈ univ.filter (fun i => 0 < d i) := mem_filter.mpr ⟨mem_univ _, hp⟩
    rw [hk] at hm
    exact hi (mem_singleton.mp hm)

theorem normalize_diagonal (hs : Hᵀ = H) (hn : ∀ i j, 0 ≤ H i j)
    (hu : H = U * diagonal d * Uᵀ) (hd : Uᵀ * H * U = diagonal d)
    (hone : (univ.filter fun i => 0 < d i).card = 1) :
    ∃ (a : S → ℝ) (c : ℝ) (W : Matrix S S ℝ),
      0 < c ∧ (∀ i, 0 ≤ a i) ∧ Normal W (fun i => a i ^ 3) ∧
      ∀ i j, H i j = c * a i * a j * W i j := by
  obtain ⟨k,hpos,hrest⟩ := unique_positive hone
  have hentry : ∃ i j, 0 < H i j := by
    by_contra! hz
    have hz' : H = 0 := Matrix.ext fun i j => le_antisymm (hz i j) (hn i j)
    rw [hz',mul_zero,zero_mul] at hd
    apply hpos.ne'
    simpa only [diagonal_apply_eq,zero_apply] using congrArg (fun X => X k k) hd.symm
  exact Normalization.of_diagonalization hs hn hentry hu hrest

/-- A checkable orthonormal diagonalization suffices. -/
theorem of_orthogonal (he : E.Simple) (h3 : E.CubicGraph)
    (hs : Hᵀ = H) (hn : ∀ i j, 0 ≤ H i j) (hu : H = U * diagonal d * Uᵀ)
    (ho : Uᵀ * U = 1) (hone : (univ.filter fun i => 0 < d i).card = 1) :
    Z E H ^ 6 ≤ Z K33 H ^ Fintype.card V := by
  have hd : Uᵀ * H * U = diagonal d := by
    rw [hu,← mul_assoc,← mul_assoc,ho,one_mul,mul_assoc,ho,mul_one]
  obtain ⟨_,_,_,hc,_,hm,hf⟩ := normalize_diagonal hs hn hu hd hone
  exact transport_plain he h3 hc hf hm

/-- Equality when at most one diagonal coefficient is nonzero. -/
theorem of_one_nonzero (he : E.Simple) (h3 : E.CubicGraph)
    (hu : H = U * diagonal d * Uᵀ)
    (hone : (univ.filter fun i => 0 < d i).card = 1)
    (hr : Fintype.card {i // d i ≠ 0} ≤ 1) :
    Z E H ^ 6 = Z K33 H ^ Fintype.card V := by
  obtain ⟨k,hk,_⟩ := unique_positive hone
  have ht (j) (hj : j ≠ k) : d j = 0 := by
    by_contra h
    exact hj (congrArg Subtype.val (Fintype.card_le_one_iff.mp hr ⟨j,h⟩ ⟨k,hk.ne'⟩))
  exact factor_eq (a := fun i => U i k) he h3 (diagonal_factor hu ht)

end Cubic
