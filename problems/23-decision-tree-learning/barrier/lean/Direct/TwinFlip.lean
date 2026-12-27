import Direct.TwinLength
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! Pair Boolean words across the first fresh test. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot
variable {I : Type} [DecidableEq I]

def turn (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

theorem consistent {t : Test I} {x y : I → Bool} (d : ℕ)
    (agree : ∀ j ∈ t.seen x, x j = y j) :
    reward d t x = reward d t y := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | stop b => rfl
    | ask i p u =>
      rw [Test.seen] at agree
      have e := agree i (mem_insert_self ..)
      rw [reward,reward,← e]
      rw [ih (t := u (x i)) (fun j h => agree j (mem_insert_of_mem h))]

theorem unaffected {t : Test I} {x : I → Bool} {i : I} {d : ℕ}
    (free : i ∉ t.seen x) : reward d t (turn i x) = reward d t x := by
  symm
  apply consistent
  intro j h
  have ne : j ≠ i := by rintro rfl; exact free h
  simp [turn,ne]

theorem paired {i : I} {p : Bool} {u : Bool → Test I}
    (fr : fresh (.ask i p u)) (x : I → Bool) (d : ℕ) :
    reward (d+1) (.ask i p u) x + reward (d+1) (.ask i p u) (turn i x) =
    gain p false * reward d (u false) x + gain p true * reward d (u true) x := by
  have flip : turn i x i = !(x i) := by simp [turn]
  rw [fresh] at fr
  have low := unaffected (d := d) (fr.2 false x)
  have high := unaffected (d := d) (fr.2 true x)
  cases h : x i <;> simp [reward,flip,h,low,high,add_comm]

end Direct.Twin
