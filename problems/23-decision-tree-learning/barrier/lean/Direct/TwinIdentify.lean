import Direct.TwinRecord

/-! Comparable sections agreeing in both signed measurements have the same outside support. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

namespace Section
variable {I : Type} {a b : Section I} {i j : I}

/-- Independent choices of distinct third bits allow the high and low
sections to be compared across a single word on the exterior. -/
theorem crossing (h : a.ordered b) (p : a.key = some i)
    (q : b.key = some j) (sep : i ≠ j) : a.hi.below b.lo := by
  have r := h (fun k => decide (k = i))
  simpa [value,p,q,Ne.symm sep,face] using r

theorem same_key (h : a.ordered b) (equal : ∀ u, a.signal u = b.signal u)
    (active : ∃ u, a.signal u ≠ 0) : a.key = b.key := by
  obtain ⟨u,nu⟩ := active
  have nv : b.signal u ≠ 0 := (equal u) ▸ nu
  have joint : a.key = none ↔ b.key = none := by
    rw [a.support nu,b.support nv,equal false,equal true]
  by_cases e : a.key = none
  · exact e.trans (joint.mp e).symm
  have f : b.key ≠ none := fun v => e (joint.mpr v)
  have some_of {v : Option I} (pos : v ≠ none) : ∃ j, v = some j := by
    cases v with
    | none => exact (pos rfl).elim
    | some w => exact ⟨w,rfl⟩
  obtain ⟨k,hk⟩ := some_of e
  obtain ⟨l,hl⟩ := some_of f
  have t := a.corner_nonzero nu (equal u)
  by_cases eq : k = l
  · rw [hk,hl,eq]
  have z := crossing h hk hl eq
  cases u
  · change a.lo = b.lo at t
    rw [← t] at z
    exact (e (a.essential.mpr (Square.antisymm a.inc z))).elim
  change a.hi = b.hi at t
  rw [t] at z
  exact (f (b.essential.mpr (Square.antisymm b.inc z))).elim

end Section

end Direct.Twin
