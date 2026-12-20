import Direct.AnchorScope

/-! Compose two fresh response procedures on disjoint sets of coordinates. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
variable {I : Type} [DecidableEq I]

/-- If a first procedure fails, continue with the second procedure. -/
def retry (r : DT I) : DT I → DT I
  | .leaf b => if b then .leaf true else r
  | .ask i u v => .ask i (retry r u) (retry r v)

omit [DecidableEq I] in
theorem retry_run (l r : DT I) (y : Input I) :
    (retry r l).run y = (l.run y || r.run y) := by
  induction l with
  | leaf b => cases b <;> simp [retry,UniformBarrier.Tree.run]
  | ask i u v hu hv => cases e : y i <;> simp [retry,UniformBarrier.Tree.run,e,hu,hv]

theorem retry_tests (l r : DT I) (y : Input I) :
    (retry r l).tested y = if l.run y then l.tested y else l.tested y ∪ r.tested y := by
  induction l with
  | leaf b => cases b <;> simp [retry,UniformBarrier.Tree.tested,UniformBarrier.Tree.run]
  | ask i u v hu hv =>
    cases e : y i <;> cases eu : u.run y <;> cases ev : v.run y <;>
      simp [retry,UniformBarrier.Tree.tested,UniformBarrier.Tree.run,e,hu,hv,eu,ev]

theorem retry_scope (l r : DT I) :
    footprint (retry r l) ⊆ footprint l ∪ footprint r := by
  induction l with
  | leaf b => cases b <;> simp [retry,footprint]
  | ask i u v hu hv =>
    intro j hj
    simp only [retry,footprint,mem_union,mem_insert] at hj ⊢
    rcases hj with eq | h | h
    · exact .inl (.inl eq)
    · rcases mem_union.mp (hu h) with p | p
      · exact .inl (.inr (.inl p))
      · exact .inr p
    rcases mem_union.mp (hv h) with p | p
    · exact .inl (.inr (.inr p))
    exact .inr p

/-- A decision procedure with no repeated probe on any run. -/
def fresh : DT I → Prop
  | .leaf _ => True
  | .ask i u v => i ∉ footprint u ∧ i ∉ footprint v ∧ fresh u ∧ fresh v

theorem retry_fresh {l r : DT I} (hl : fresh l) (hr : fresh r)
    (d : Disjoint (footprint l) (footprint r)) : fresh (retry r l) := by
  induction l with
  | leaf b => cases b <;> simp [retry,fresh,hr]
  | ask i u v hu hv =>
    rw [fresh] at hl
    rw [footprint] at d
    have far : i ∉ footprint r := disjoint_left.mp d (mem_insert_self _ _)
    have iu : footprint u ⊆ insert i (footprint u ∪ footprint v) :=
      subset_union_left.trans (subset_insert _ _)
    have iv : footprint v ⊆ insert i (footprint u ∪ footprint v) :=
      subset_union_right.trans (subset_insert _ _)
    rw [retry,fresh]
    refine ⟨?_,?_,hu hl.2.2.1 (d.mono_left iu),hv hl.2.2.2 (d.mono_left iv)⟩
    · exact fun h => (mem_union.mp (retry_scope _ _ h)).elim hl.1 far
    exact fun h => (mem_union.mp (retry_scope _ _ h)).elim hl.2.1 far

end Hunt

end Direct.Anchor
