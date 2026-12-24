import Direct.CrownSpan

/-! A missing constant over the side hull makes a constant inner answer costly. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {S : Finset I}
    {f J : Fb I} {z : Input I} {b : Bool} {i : I}

theorem Span.V_le (h : Span S J f b z) : V J ≤ V f := by
  obtain ⟨y,e⟩ := h.exists_copy
  exact e ▸ V_slice S y f

theorem Span.U_le (h : Span S J f b z) (a : Bool) : U a J ≤ U a f := by
  obtain ⟨y,e⟩ := h.exists_copy
  exact e ▸ U_slice a S y f

theorem Span.V_two (h : Span S J f b z) (out : i ∉ S)
    (other : copies f J S i (!(z i))) (a : Bool) : V J ≤ V (atBit f i a) := by
  have p : copies f J S i a := by
    by_cases same : a = z i
    · rw [same]
      exact h.agrees i out
    have side : a = !(z i) := by
      cases a <;> cases t : z i <;> simp [t] at same ⊢
    rw [side]
    exact other
  obtain ⟨y,rfl,e⟩ := p
  have cost := V_slice S y (atBit f i (y i))
  rwa [slice_outer f y out,pin_self,e] at cost

omit [Fintype I] in
theorem Span.has_gap (h : Span S J f b z) (eq : J = flat b) :
    hole f b z ∧ attainable f b := by
  obtain ⟨y,e⟩ := h.exists_copy
  rw [eq] at e
  constructor
  · constructor
    · have d : f z = !b := by
        have t : splice S z z = z := by ext j; simp [splice]
        simpa only [slice,t,flat] using congrFun h.miss z
      rw [d]
      cases b <;> decide
    intro k
    by_cases ins : k ∈ S
    · exact ⟨splice S z y,congrFun e z,by simp [splice,ins]⟩
    obtain ⟨w,p,g⟩ := h.agrees k ins
    rw [eq] at g
    exact ⟨splice S z w,congrFun g z,by simp [splice,ins,p]⟩
  exact ⟨splice S z y,congrFun e z⟩

theorem Span.flat_b (h : Span S J f b z) (eq : J = flat b) :
    1 ≤ V f ∧ 2 ≤ U b f := by
  obtain ⟨d,p⟩ := h.has_gap eq
  exact ⟨V_positive (from_hole p d), U_hole ⟨_,d⟩ p⟩

theorem Span.dead_inner (h : Span S J f b z) (d : ¬ live J) : U b J ≤ V f := by
  obtain ⟨c,rfl⟩ := flat_of_dead d
  rw [U_flat]
  by_cases eq : c = b
  · subst c
    rw [if_pos rfl]
    exact (h.flat_b rfl).1
  rw [if_neg eq]
  exact Nat.zero_le _

end Direct.Crown
