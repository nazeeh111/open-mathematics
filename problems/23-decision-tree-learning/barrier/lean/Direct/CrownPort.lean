import Direct.CrownPrune

/-! A disjoint Boolean block whose formal value dominates every remaining raw test. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f J : Fb I} {Q : Bool → Fb I}
    {i : I} {S : Finset I}

def strong (Q : Bool → Fb I) : Prop :=
  ∀ b x, Q b x = !b → Q (!b) x = !b ∧ ∀ i a, Q (!b) (pin x i a) = !b

structure Split (S : Finset I) (J : Fb I) (Q : Bool → Fb I) (f : Fb I) : Prop where
  inner : sees J S
  side : ∀ b, sees (Q b) (univ \ S)
  run : ∀ x, f x = Q (J x) x
  first : strong Q

omit [Fintype I] in
theorem sees_pin (p : sees f S) (i : I) (a : Bool) : sees (atBit f i a) S := by
  intro x y d
  apply p
  intro j hj
  by_cases ne : j = i
  · simp [pin,ne]
  simp [pin,ne,d j hj]

omit [Fintype I] in
theorem pin_else (p : sees f S) (out : i ∉ S) (x : Input I) (a : Bool) :
    f (pin x i a) = f x :=
  p _ _ (by
    intro j hj
    have ne : j ≠ i := by rintro rfl;exact out hj
    simp [pin,ne])

theorem Split.open_inner (h : Split S J Q f) (ins : i ∈ S) (a : Bool) :
    Split S (atBit J i a) Q (atBit f i a) := by
  refine ⟨sees_pin h.inner _ _,h.side,?_,h.first⟩
  intro x
  simp only [atBit,h.run]
  exact pin_else (h.side _) (by simp [ins]) x a

def fixing (Q : Bool → Fb I) (i : I) (a : Bool) := fun b => atBit (Q b) i a

theorem Split.open_side (h : Split S J Q f) (out : i ∉ S) (a : Bool) :
    Split S J (fixing Q i a) (atBit f i a) := by
  refine ⟨h.inner,(fun b => sees_pin (h.side b) i a),?_,?_⟩
  · intro x
    simp only [fixing,atBit,h.run,pin_else h.inner out]
  intro b x e
  have p := h.first b (pin x i a) e
  refine ⟨p.1,?_⟩
  intro j c
  simp only [fixing,atBit]
  by_cases ne : j = i
  · rw [ne,pin_twice]
    exact p.1
  rw [pin_commute x c a ne]
  exact p.2 j c

theorem Split.recover (h : Split S J Q f) {b : Bool} {y : Input I} (hit : J y = b) :
    slice f (univ \ S) y = Q b := by
  funext x
  have eq : J (splice (univ \ S) x y) = b := by
    rw [← hit]
    exact h.inner _ _ (by intro i hi; simp [splice,hi])
  rw [slice,h.run,eq]
  exact h.side _ _ _ (by intro i hi; simp [splice,hi])

theorem Split.at_answer (h : Split S J Q f) {b : Bool} (fixed : J = flat b) :
    f = Q b := by
  funext x
  rw [h.run,fixed]
  rfl

end Direct.Crown
