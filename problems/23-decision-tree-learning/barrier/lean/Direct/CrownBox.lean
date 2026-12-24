import Direct.CrownHull

/-! The directional cost is one exactly for nonempty subcubes. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fb I} {c : Bool} {z : Input I}

def box (f : Fb I) (c : Bool) := ∃ (S : Finset I) (z : Input I),
    ∀ x, f x = c ↔ ∀ i ∈ S, x i = z i

omit [DecidableEq I] [Fintype I] in
theorem box_has_no_hole (h : box f c) : ¬ ∃ x, hole f c x := by
  obtain ⟨S,v,p⟩ := h
  rintro ⟨x,d,e⟩
  apply d
  apply (p x).mpr
  intro i hi
  obtain ⟨y,hy,eq⟩ := e i
  exact eq.symm.trans ((p y).mp hy i hi)

omit [DecidableEq I] in
theorem box_of_no_hole (yes : attainable f c) (h : ¬ ∃ x, hole f c x) : box f c := by
  obtain ⟨v,p⟩ := yes
  refine ⟨univ.filter (fun i => ∀ y, f y = c → y i = v i),v,?_⟩
  intro x
  refine ⟨fun e i hi => (mem_filter.mp hi).2 x e,?_⟩
  intro eq
  by_contra bad
  refine h ⟨x,bad,?_⟩
  intro i
  by_contra none
  have ne : v i ≠ x i := fun e => none ⟨v,p,e⟩
  apply ne
  symm
  apply eq
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro y hy
  have nr : y i ≠ x i := fun e => none ⟨_,hy,e⟩
  cases a : v i <;> cases b : x i <;> cases e : y i <;> simp [a,b,e] at *

theorem U_of_box (h : box f c) : U c f ≤ 1 := by
  obtain ⟨S,v,p⟩ := h
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have e : f = flat c := funext (fun x => (p x).mpr (by simp))
    rw [e,U_flat]
    simp
  | @insert i S out ih =>
    have hit : U c (atBit f i (v i)) ≤ 1 := by
      apply ih
      intro x
      change f (pin x i (v i)) = c ↔ _
      rw [p]
      constructor
      · intro e j hj
        have ne : j ≠ i := by rintro rfl; exact out hj
        simpa [pin,ne] using e j (mem_insert_of_mem hj)
      intro e j hj
      by_cases ne : j = i
      · simp [pin,ne]
      simp [pin,ne,e j ((mem_insert.mp hj).resolve_left ne)]
    have miss : U c (atBit f i (!(v i))) = 0 := by
      apply no_mark
      rintro ⟨x,hx⟩
      have d := (p _).mp hx i (mem_insert_self _ _)
      simp [pin] at d
    have step := U_step c f i
    cases e : v i <;> simp [e] at hit miss <;> omega

theorem U_iff_box (yes : attainable f c) : U c f = 1 ↔ box f c := by
  constructor
  · intro one
    apply box_of_no_hole yes
    intro d
    have := U_hole d yes
    omega
  intro h
  obtain ⟨v,p⟩ := yes
  exact le_antisymm (U_of_box h) (mark_value (U_realized _ _) v p)

end Direct.Crown
