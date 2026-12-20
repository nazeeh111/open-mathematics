import Direct.ExplainExposure
import Direct.ExplainSix

/-! Adaptive exposure bound for a fixed set of six narrow terms. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Short
open UniformBarrier

variable {I E : Type} [DecidableEq I] [Fintype I]

/-- Survival to the narrow stage for a fixed list of six terms. It
suffices to prescribe each value when the term is actually tested. -/
theorem six_cost (tree : UniformBarrier.Tree I)
    (V : Finset E) (A : E → Finset I) (tag : E → Input I)
    (C : Finset (Input I)) {t : ℕ} (num : V.card = 6)
    (thin : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 256 * (A i ∩ A j).card ≤ t)
    (amount : ∀ X ∈ C, ∀ e ∈ V, t ≤ 2*((tree.tested X) ∩ A e).card)
    (keep : ∀ X ∈ C, ∀ e ∈ V, ∀ i ∈ A e, i ∈ tree.tested X → X i = tag e i) :
    C.card * 2^(3*t-t/16) ≤ Fintype.card (Input I) := by
  apply exposure tree (V.biUnion A) C _ (fun X hx => six V _ A num (amount X hx) thin)
  intro X hx Y hy i hi tx ty
  obtain ⟨e,he,h⟩ := mem_biUnion.mp hi
  exact (keep X hx e he i h tx).trans (keep Y hy e he i h ty).symm

end Short

end Direct.Explain
