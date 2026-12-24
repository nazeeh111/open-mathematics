import Direct.CrownSolo
import Direct.CrownBox

/-! If a residual side becomes the selected constant, its parent still contributes a cherry. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f J : Fb I} {Q : Bool → Fb I}
    {b : Bool} {i : I} {S : Finset I}

theorem active_of_two (h : 2 ≤ U b J) : live J := by
  by_contra dead
  obtain ⟨c,e⟩ := flat_of_dead dead
  rw [e,U_flat] at h
  split at h <;> omega

theorem both_one (h : 2 ≤ U b J)
    (no : ¬∃ a, 2 ≤ U b (atBit J i a)) (a : Bool) :
    attainable (atBit J i a) b := by
  push_neg at no
  have p := no false
  have q := no true
  have r := U_step b J i
  by_contra bad
  have y := no_mark bad
  cases a <;> omega

theorem Split.available (h : Split S J Q f) (a : attainable J b) :
    V (Q b) ≤ V f := by
  obtain ⟨x,t⟩ := a
  exact h.recover t ▸ V_slice (univ \ S) x f

theorem Split.if_b (h : Split S J Q f) (out : i ∉ S) (on : live J)
    (side : live (Q b)) {a : Bool} (eq : atBit (Q b) i a = flat b) :
    live (atBit f i a) := by
  obtain ⟨x,p⟩ := live_values side (!b)
  obtain ⟨y,hy⟩ := live_values on b
  obtain ⟨z,hz⟩ := live_values on (!b)
  have g := h.open_side out a
  have yes : slice (atBit f i a) (univ \ S) y = flat b :=
    (g.recover hy).trans eq
  have no : slice (atBit f i a) (univ \ S) z x = !b :=
    (congrFun (g.recover hz) x).trans ((h.first _ _ p).2 i a)
  refine ⟨splice (univ \ S) x y,splice (univ \ S) x z,?_⟩
  change slice (atBit f i a) (univ \ S) y x ≠ slice (atBit f i a) (univ \ S) z x
  rw [no,yes]
  cases b <;> simp [flat]

theorem Split.side_cost (h : Split S J Q f) (out : i ∉ S) (on : live J)
    (side : live (Q b)) (a : Bool)
    (dead : ¬live (atBit (Q b) i a)) : U b (atBit (Q b) i a) ≤ V (atBit f i a) := by
  obtain ⟨c,e⟩ := flat_of_dead dead
  rw [e,U_flat]
  split
  · rename_i eq
    subst c
    exact V_positive (h.if_b out on side e)
  exact Nat.zero_le _

end Direct.Crown
