import Direct.AnchorTrack
import Direct.AnchorReach

/-! Coverage of the marked nonconstant terms yields a legal frequent variable. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

theorem pins_touch {t : UniformBarrier.Tree I} {a y : Input I} {E D U : Finset I}
    (cert : ∀ z, Agrees (E ∪ D) z (atZero a y E) → t.run z = t.run (atZero a y E))
    (ne : U ≠ ∅) (nz : cf (fixAt E (full y) (lifted K t a)) U ≠ 0) :
    ∃ i ∈ D, i ∈ U := by
  by_contra! miss
  apply nz
  let val : K := if t.run (atZero a y E) then 1 else 0
  apply Eq.trans _ (constant_below (I := I) val (k := 1) (by decide) U
    (card_pos.mpr (nonempty_iff_ne_empty.mpr ne)))
  unfold cf
  apply sum_congr rfl
  intro X hx
  have eq : Agrees (E ∪ D) (flip a ((X \ E) ∪ (full y ∩ E))) (atZero a y E) := by
    intro i hi
    by_cases old : i ∈ E
    · simp [flip,atZero,old,full]
    have hD := (mem_union.mp hi).resolve_left old
    have out : i ∉ X := fun h => miss i hD (mem_powerset.mp hx h)
    simp [flip,atZero,old,out]
  simp only [fixAt,lifted,cert _ eq,val]

def freq (H : Finset (Finset I)) (i : I) : ℕ := (H.filter fun U => i ∈ U).card

omit [Fintype I] in
theorem pigeon {D : Finset I} {H : Finset (Finset I)} (pos : H.Nonempty)
    (all : ∀ U ∈ H, ∃ i ∈ D, i ∈ U) :
    ∃ i ∈ D, H.card ≤ D.card * freq H i := by
  have bound : H.card ≤ ∑ i ∈ D, freq H i := by
    have sub : H ⊆ D.biUnion fun i => H.filter fun U => i ∈ U := by
      intro U hu
      obtain ⟨i,hi,mem⟩ := all U hu
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hu,mem⟩⟩
    exact (card_le_card sub).trans card_biUnion_le
  obtain ⟨U,hu⟩ := pos
  obtain ⟨j,hj,_⟩ := all U hu
  obtain ⟨i,hi,high⟩ := exists_max_image D (freq H) ⟨j,hj⟩
  refine ⟨i,hi,bound.trans ?_⟩
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
    (sum_le_sum (s := D) (f := freq H) (g := fun _ => freq H i) high)

theorem popular {t : UniformBarrier.Tree I} {a y : Input I} {E : Finset I}
    {H : Finset (Finset I)} {d : ℕ}
    (safe : ¬ dangerous K t d (y,a)) (easy : ¬ reachable t d (a,y))
    (inv : marked d (full y) (lifted K t a) E H) (pos : H.Nonempty) :
    ∃ i, i ∉ E ∧ H.card ≤ d * freq H i := by
  have z : ¬difficult t d a y E := fun h => easy ⟨E,h⟩
  unfold difficult at z
  push_neg at z
  obtain ⟨D,dis,card,cert⟩ := z
  have all : ∀ U ∈ H, ∃ i ∈ D, i ∈ U := by
    intro U hu
    obtain ⟨ne,lt,nz⟩ := inv.1 _ hu
    have eq := reliable safe E U lt.le
    exact pins_touch (K := K) cert ne (fun h => nz (eq.trans h))
  obtain ⟨i,hi,b⟩ := pigeon pos all
  exact ⟨i,disjoint_left.mp dis hi,b.trans (Nat.mul_le_mul_right _ card.le)⟩

end Direct.Anchor
