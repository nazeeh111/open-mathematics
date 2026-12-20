import Direct.AnchorScore
import Direct.AnchorSum

/-! A uniform bound on monomials arriving from above the second cutoff. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

/-- A high term that can contribute to a small monomial at some stage
along a fixed input. No independence of the chosen coordinates is assumed. -/
def dangerous (K : Type) [Field K] (t : UniformBarrier.Tree I) (d : ℕ)
    (w : sample I) : Prop :=
  ∃ U : Finset I, 6*d ≤ U.card ∧ (U \ full w.1).card ≤ d ∧ cf (lifted K t w.2) U ≠ 0

theorem danger_path (t : UniformBarrier.Tree I) (d : ℕ) (w : sample I)
    (h : dangerous K t d w) :
    ∃ p ∈ paths t, trouble p d w := by
  obtain ⟨U,size,miss,nz⟩ := h
  rw [coeff] at nz
  obtain ⟨p,hp,n⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨sub,ok⟩ := term_location n
  refine ⟨p,(mem_filter.mp hp).1,?_,?_⟩
  · have inc : U ∩ full w.1 ⊆ marks p.1 (ones I) w.1 := by
      intro j hj
      obtain ⟨hu,hy⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨sub hu,(mem_filter.mp hy).2⟩
    have le := card_le_card inc
    have eq : (U \ full w.1).card + (U ∩ full w.1).card = U.card :=
      card_sdiff_add_card_inter _ _
    omega
  apply le_trans _ miss
  apply card_le_card
  intro j hj
  obtain ⟨hs,b,ne⟩ := mem_filter.mp hj
  have mem : j ∈ U := by
    by_contra ha
    exact ne (ok j (mem_sdiff.mpr ⟨hs,ha⟩))
  exact mem_sdiff.mpr ⟨mem,by simp [full,b]⟩

theorem danger_mass (K : Type) [Field K] (t : UniformBarrier.Tree I) (d : ℕ) :
    ratMass (dangerous K t d) ≤ (t.leaves : ℚ) * (2/3 : ℚ)^d := by
  apply (pair_union (paths t) _ (fun p => trouble p d) (danger_path t d)).trans
  have b : ∑ p ∈ paths t, ratMass (trouble p d) ≤ ∑ _p ∈ paths t, (2/3:ℚ)^d :=
    sum_le_sum fun p _ => trouble_mass p d
  rw [sum_const,nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast path_bound t) (by positivity))

end Direct.Anchor
