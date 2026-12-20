import Direct.ExplainSigned
import Direct.ExplainPlane

/-! Recovery from a short conflicting path with few zeros. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

namespace Plane
open Table

variable {I G L P E M B : Type} [Fintype G] [Nonempty G] [Fintype L] [Nonempty L]
  [DecidableEq I] [Fintype E] [DecidableEq B]
  {U : Table I E} {V : Table I M}
  {s k q : ℕ} {R : E → Finset B} {C : I → Finset B}

/-- A conflicting literal is a tested zero on a positive bit, or a
tested one on a negative bit. The extra pool bits are positive. -/
theorem Local.path (a : Local U V G L P s q)
    (cost : U.Charges R C)
    (boundsG : (k+2)*s < Fintype.card G * k * (a.u+1))
    (boundsL : (k+2)*s*a.q ≤ Fintype.card G * (Fintype.card L * a.v))
    (signs : ∀ e g l p, ∀ D ⊆ a.W g, D.card ≤ a.u →
      ∃ j, ∀ i ∈ V.B j, i ∈ U.B e ∨ i ∈ a.guard e g l p ∨
        (i ∈ a.W g ∧ i ∉ D ∧ i ∈ V.tag j))
    (S Z : Finset I) (tested : S.card ≤ 2*s) (zeros : Z.card ≤ s)
    (conflict : ∀ j, ∃ i ∈ V.B j, i ∈ S ∧ (i ∈ Z ↔ i ∈ V.tag j)) :
    ∃ T, covers R T ∧ T.card ≤ 4*s := by
  obtain ⟨g,l,hg,hl⟩ := signed_location a.W a.A a.groups a.lines a.inside
    boundsG boundsL S Z tested zeros
  have emp : U.misses S = ∅ := by
    ext e
    simp only [not_mem_empty,iff_false]
    intro he
    have miss : Disjoint (U.B e) S := (mem_filter.mp he).2
    obtain ⟨p,hp⟩ := a.avoid e g l (S ∩ a.A g l) inter_subset_right hl
    obtain ⟨j,row⟩ := signs e g l p (Z ∩ a.W g) inter_subset_right hg
    obtain ⟨i,hi,ins,bad⟩ := conflict j
    rcases row i hi with base | guard | ⟨pos,free,tag⟩
    · exact disjoint_left.mp miss base ins
    · exact disjoint_left.mp hp guard (mem_inter.mpr ⟨ins,a.slot _ _ _ _ guard⟩)
    exact free (mem_inter.mpr ⟨bad.mpr tag,pos⟩)
  obtain ⟨T,cover,le⟩ := cost.cover S
  rw [emp,card_empty] at le
  exact ⟨T,cover,by omega⟩

end Plane

end Direct.Explain
