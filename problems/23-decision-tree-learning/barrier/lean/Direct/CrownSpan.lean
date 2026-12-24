import Direct.CrownDirection

/-! Projective copies with a missing corner and restriction on one side. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {S : Finset I} {f J : Fb I} {z : Input I} {b : Bool}
    {i : I}

/-- A copy of J on each cell of some family of side words. Their
subcube hull contains a cell with the opposite constant. -/
structure Span (S : Finset I) (J f : Fb I) (b : Bool) (z : Input I) : Prop where
  miss : slice f S z = flat (!b)
  exists_copy : ∃ y, slice f S y = J
  agrees : ∀ i ∉ S, ∃ y, y i = z i ∧ slice f S y = J

theorem slice_inner (f : Fb I) (y : Input I) (ins : i ∈ S) (a : Bool) :
    slice (atBit f i a) S y = atBit (slice f S y) i a := by
  funext x
  apply congrArg f
  ext k
  by_cases ik : k = i
  · simp [pin,splice,ik,ins]
  simp [pin,splice,ik]

theorem slice_outer (f : Fb I) (y : Input I) (out : i ∉ S) (a : Bool) :
    slice (atBit f i a) S y = slice f S (pin y i a) := by
  funext x
  apply congrArg f
  ext k
  by_cases ik : k = i
  · simp [pin,splice,ik,out]
  simp [pin,splice,ik]

theorem Span.inside (h : Span S J f b z) (ins : i ∈ S) (a : Bool) :
    Span S (atBit J i a) (atBit f i a) b z := by
  constructor
  · rw [slice_inner f _ ins,h.miss]
    rfl
  · obtain ⟨y,e⟩ := h.exists_copy
    exact ⟨y,by rw [slice_inner f _ ins,e]⟩
  intro j out
  obtain ⟨y,p,e⟩ := h.agrees j out
  exact ⟨y,p,by rw [slice_inner f _ ins,e]⟩

def copies (f J : Fb I) (S : Finset I) (i : I) (a : Bool) :=
  ∃ y, y i = a ∧ slice f S y = J

theorem Span.outside (h : Span S J f b z) (out : i ∉ S)
    (single : ¬ copies f J S i (!(z i))) : Span S J (atBit f i (z i)) b z := by
  have keep (y : Input I) (e : slice f S y = J) :
      slice (atBit f i (z i)) S y = J := by
    have same : y i = z i := by
      by_contra bad
      apply single
      refine ⟨y,?_,e⟩
      cases p : y i <;> cases q : z i <;> simp [p,q] at bad ⊢
    rw [slice_outer _ _ out,← same,pin_self,e]
  constructor
  · rw [slice_outer _ _ out,pin_self,h.miss]
  · obtain ⟨y,e⟩ := h.exists_copy
    exact ⟨y,keep y e⟩
  intro j k
  obtain ⟨y,p,e⟩ := h.agrees j k
  exact ⟨y,p,keep y e⟩

end Direct.Crown
