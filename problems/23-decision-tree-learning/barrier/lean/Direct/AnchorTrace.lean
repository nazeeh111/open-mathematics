import Direct.AnchorProgress
import Direct.AnchorCount
import Direct.AnchorIsolate

/-! End-to-end invariants for a walk on the two truncated lists. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

/-- A possible prefix of the traversal. Only the displayed bit is used to
decide the successor once a frequent free variable has been selected. -/
inductive Trace (d : ℕ) (f : Map I K) (Y : Finset I) :
    Finset I → Finset (Finset I) → ℕ → Prop where
  | root : Trace d f Y ∅ (start d f) 0
  | move {E H z i} (hist : Trace d f Y E H z) (more : H.Nonempty)
      (free : i ∉ E) (hit : H.card ≤ d * freq H i) :
      Trace d f Y (insert i E)
        (advance (fixAt (insert i E) Y (low (6*d) f)) Y H i)
        (if i ∈ Y then z else z+1)

theorem budgets {d z : ℕ} {E Y : Finset I} {H : Finset (Finset I)} {f : Map I K}
    (hist : Trace d f Y E H z) :
    d^z * H.card ≤ (d-1)^z * (start d f).card := by
  induction hist with
  | root => simp
  | move _ _ _ hit ih => exact step_cost _ hit ih

theorem invariant {d z : ℕ} {E Y : Finset I} {H : Finset (Finset I)} {f : Map I K}
    (clear : ∀ U ⊆ Y, d ≤ U.card → cf f U = 0) (hist : Trace d f Y E H z) :
    marked d Y f E H := by
  induction hist with
  | root => exact initial clear
  | move _ _ free _ ih => exact carry ih free

theorem traversal {t : UniformBarrier.Tree I} {a y : Input I} {d z : ℕ}
    {E : Finset I} {H : Finset (Finset I)}
    (easy : ¬ reachable t d (a,y))
    (safe : ¬ dangerous K t d (y,a))
    (quiet : ¬ liveHigh K t d (y,a))
    (hist : Trace d (lifted K t a) (full y) E H z) :
    (H.Nonempty → ∃ i, i ∉ E ∧ H.card ≤ d * freq H i) ∧
    ((H = ∅ ∨ (d-1)^z * (start d (lifted K t a)).card < d^z) →
     fixAt E (full y) (low (6*d) (lifted K t a)) ∅ = lifted K t a (full y)) := by
  have clear : ∀ U ⊆ full y, d ≤ U.card → cf (lifted K t a) U = 0 := by
    intro U sub big
    exact Classical.byContradiction fun ne => quiet ⟨U,sub,big,ne⟩
  have good := invariant clear hist
  refine ⟨popular safe easy good,?_⟩
  intro stop
  have e : H = ∅ := stop.elim id (exhausted (budgets hist))
  rw [e] at good
  exact end_value clear good

theorem begin_size (K : Type) [Field K] (t : UniformBarrier.Tree I)
    {d : ℕ} (pos : 0 < d) :
    ∑ a : Input I, (start d (lifted K t a)).card ≤ t.leaves * (trials I * 2^(d-1)) := by
  apply le_trans _ (sparse K t (d-1))
  apply sum_le_sum
  intro a _
  apply card_le_card
  intro U h
  obtain ⟨ok,_,size,nz⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨ok,by omega,nz⟩

end Direct.Anchor
