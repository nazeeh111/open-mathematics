import Direct.CrownSimple
import Direct.CrownPair

/-! Swap the two factors of a conjunction or a disjunction when one remaining side is cheap. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f J : Fb I} {Q : Bool → Fb I}
    {b : Bool} {S : Finset I}

/-- The side that does not depend on the tested coordinate. -/
def opposite (J : Fb I) (b : Bool) : Bool → Fb I :=
  fun c => if c = b then J else flat (!b)

theorem Split.reorder (h : Split S J Q f) (side : live (Q b))
    (dead : ¬live (Q (!b))) :
    Split (univ \ S) (Q b) (opposite J b) f := by
  obtain ⟨z,p⟩ := live_values side (!b)
  obtain ⟨a,e⟩ := flat_of_dead dead
  have eq : Q (!b) = flat (!b) := by
    have d : a = !b := (congrFun e z).symm.trans (h.first b z p).1
    exact e.trans (congrArg flat d)
  refine ⟨h.side b,?_,?_,?_⟩
  · intro c
    have ss : univ \ (univ \ S) = S := by ext i; simp
    rw [ss]
    by_cases same : c = b
    · simpa only [opposite,if_pos same] using (h.inner : sees J S)
    simp [opposite,same,sees,flat]
  · intro x
    rw [h.run]
    cases b <;> simp only [Bool.not_true,Bool.not_false] at eq ⊢
    · cases t : Q false x <;> cases j : J x <;> simp [opposite,flat,eq,t,j]
    cases t : Q true x <;> cases j : J x <;> simp [opposite,flat,eq,t,j]
  intro c x hx
  cases b <;> cases c <;> simp [opposite,flat] at hx ⊢

theorem Split.light_factor (h : Split S J Q f) (side : live (Q b))
    (few : V (Q false) + V (Q true) < 2) :
    V (Q b) = 1 ∧ Split (univ \ S) (Q b) (opposite J b) f := by
  have t := V_positive side
  constructor
  · cases b <;> omega
  apply h.reorder side
  intro bad
  have p := V_positive bad
  cases b <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

end Direct.Crown
