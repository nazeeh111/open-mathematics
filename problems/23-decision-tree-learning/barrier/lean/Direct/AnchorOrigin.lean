import Direct.AnchorPin
import Direct.AnchorDanger

/-! Low coefficients stay correct at every stage outside one event. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Field K]

theorem parent {g : Map I K} {i : I} {E Y U : Finset I}
    (fresh : i ∉ E) (nz : cf (fixAt (insert i E) Y g) U ≠ 0) :
    i ∉ U ∧ (cf (fixAt E Y g) U ≠ 0 ∨ i ∈ Y ∧ cf (fixAt E Y g) (insert i U) ≠ 0) := by
  have miss : i ∉ U := disjoint_right.mp (fixed_gone nz) (mem_insert_self _ _)
  refine ⟨miss,?_⟩
  rw [update _ _ fresh miss] at nz
  by_cases bit : i ∈ Y
  · rw [if_pos bit] at nz
    by_cases z : cf (fixAt E Y g) U = 0
    · rw [z,zero_add] at nz
      exact .inr ⟨bit,nz⟩
    exact .inl z
  rw [if_neg bit,add_zero] at nz
  exact .inl nz

theorem origin {f g : Map I K} {E Y U : Finset I}
    (diff : cf (fixAt E Y f) U ≠ cf (fixAt E Y g) U) :
    ∃ V, V \ Y ⊆ U ∧ cf f V ≠ cf g V := by
  induction E using Finset.induction_on generalizing U with
  | empty =>
    rw [fix_empty,fix_empty] at diff
    exact ⟨U,sdiff_subset,diff⟩
  | @insert i E hi ih =>
    have out : i ∉ U := by
      intro hit
      rw [next hi Y f,next hi Y g,pin_in _ hit,pin_in _ hit] at diff
      exact diff rfl
    rw [update _ _ hi out,update _ _ hi out] at diff
    by_cases e : cf (fixAt E Y f) U = cf (fixAt E Y g) U
    · rw [e] at diff
      by_cases h : i ∈ Y
      · rw [if_pos h,if_pos h] at diff
        obtain ⟨V,sub,ne⟩ := ih (U := insert i U) fun q => diff (by rw [q])
        refine ⟨V,?_,ne⟩
        intro j hj
        exact (mem_insert.mp (sub hj)).resolve_left fun eq =>
          (mem_sdiff.mp hj).2 (eq.symm ▸ h)
      simp [h] at diff
    exact ih e

variable [Fintype I]

theorem reliable {t : UniformBarrier.Tree I} {d : ℕ} {w : sample I}
    (safe : ¬dangerous K t d w) (E U : Finset I) (sm : U.card ≤ d) :
    cf (fixAt E (full w.1) (low (6*d) (lifted K t w.2))) U =
      cf (fixAt E (full w.1) (lifted K t w.2)) U := by
  by_contra bad
  obtain ⟨V,sub,ne⟩ := origin bad
  rw [cut_coeff] at ne
  by_cases h : V.card < 6*d
  · exact ne (if_pos h)
  rw [if_neg h] at ne
  exact safe ⟨V,not_lt.mp h,(card_le_card sub).trans sm,Ne.symm ne⟩

end Direct.Anchor
