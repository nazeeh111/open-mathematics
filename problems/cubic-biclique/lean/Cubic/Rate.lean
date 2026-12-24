import Cubic.Benchmark
import Cubic.RateClass
import Cubic.RateConverse
import Cubic.Rank

/-! The quantitative calibration and its equality case with spectral data supplied. -/
noncomputable section
namespace Cubic
open Finset Matrix Stability
open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S] {H U : Matrix S S ℝ} {d : S → ℝ}

omit [DecidableEq S] in
theorem rank_positive (hone : (univ.filter fun i => 0 < d i).card = 1)
    (hr : H.rank = Fintype.card {i // d i ≠ 0}) : 0 < H.rank := by
  obtain ⟨k,hk,_⟩ := unique_positive hone
  rw [hr]
  exact Fintype.card_pos_iff.mpr ⟨⟨k,hk.ne'⟩⟩

/-- The scale is a genuine maximum. Rank one is equivalent to unit normalized
benchmark. The other cases have a uniform explicit stability rate. -/
theorem calibration (hs : Hᵀ = H) (hn : ∀ i j, 0 ≤ H i j)
    (hu : H = U * diagonal d * Uᵀ) (hd : Uᵀ * H * U = diagonal d)
    (hone : (univ.filter fun i => 0 < d i).card = 1)
    (hr : H.rank = Fintype.card {i // d i ≠ 0}) :
    0 < cubicScale H ∧ IsGreatest (scaleValues H) (cubicScale H) ∧
      1 ≤ kappa H ∧ kappa H ≤ 16 ∧ (kappa H = 1 ↔ H.rank = 1) := by
  obtain ⟨a,c,W,hc,ha,h,hf⟩ := normalize_diagonal hs hn hu hd hone
  have hsc := (Rate.scalar_id h hc ha hf).1
  have hκ := Rate.range h hc ha hf
  refine ⟨hc.trans_eq hsc.symm,?_,hκ.1,hκ.2,?_,?_⟩
  · rw [hsc]
    exact Rate.attained h hc ha hf
  · intro heq
    have hp := rank_positive hone hr
    by_contra hne
    have hv := varies_of_nonfactor ha hf (nonfactor (by omega : 1 < H.rank) c a)
    exact (Rate.strict h hc ha hf hv).ne' heq
  · intro ho
    obtain ⟨he,h₃,_⟩ := Rate.cube_valid
    have hsym (i j : S) : H i j = H j i := congrArg (fun M : Matrix S S ℝ => M j i) hs
    refine Rate.equality_forces_one h hc ha hf hsym he h₃ ?_ ?_
    · rw [Rate.cube_outside]
      decide
    exact of_one_nonzero he h₃ hu hone (hr.symm.trans_le ho.le)

/-- A single bound that needs no case split by the user. -/
theorem quantitative_of_diagonal {V : Type*} [Fintype V] [DecidableEq V] {E : Edges V}
    (he : E.Simple) (h3 : E.CubicGraph)
    (hs : Hᵀ = H) (hn : ∀ i j, 0 ≤ H i j)
    (hu : H = U * diagonal d * Uᵀ) (hd : Uᵀ * H * U = diagonal d)
    (hone : (univ.filter fun i => 0 < d i).card = 1) :
    Z E H ≤ (kappa H ^ (-1 / 2 ^ 30 : ℝ)) ^ outsideCount E *
      Z K33 H ^ ((Fintype.card V : ℝ) / 6) := by
  obtain ⟨a,c,W,hc,ha,h,hf⟩ := normalize_diagonal hs hn hu hd hone
  by_cases hv : Varies W (fun i => a i ^ 3)
  · exact Rate.explicit_bound h hc ha hn hf hv he h3
  rw [Rate.constant_benchmark h hc ha hf hv,Real.one_rpow,one_pow]
  apply root_six (Z_nonneg _ hn) (Z_nonneg _ hn) zero_le_one
  rw [one_pow,one_mul]
  exact transport_plain he h3 hc hf h

end Cubic
