import Direct.CrownPort
import Direct.CrownLedger

/-! A zero answer to a disjoint OR preserves both independent subproblems. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f g h : Fb I}
    {i : I} {S : Finset I}

/-- Two disjoint blocks on a common input cube. -/
structure Apart (S : Finset I) (g h f : Fb I) : Prop where
  left : sees g S
  right : sees h (univ \ S)
  law : ∀ x, f x = (g x || h x)

theorem Apart.swap (d : Apart S g h f) : Apart (univ \ S) h g f := by
  refine ⟨d.right,?_,fun x => (d.law x).trans (Bool.or_comm _ _)⟩
  suffices univ \ (univ \ S) = S by rw [this]; exact d.left
  ext x
  simp

theorem Apart.pin (d : Apart S g h f) (inside : i ∈ S) (b : Bool) :
    Apart S (atBit g i b) h (atBit f i b) := by
  refine ⟨sees_pin d.left i b,d.right,?_⟩
  intro x
  simp only [atBit,d.law,pin_else d.right (by simp [inside] : i ∉ univ \ S)]

theorem Apart.keep (d : Apart S g h f) {x : Input I} (p : g x = false) :
    slice f (univ \ S) x = h := by
  funext y
  have eq : g (splice (univ \ S) y x) = false :=
    (d.left _ x (by intro j hj; simp [splice,hj])).trans p
  rw [slice,d.law,eq,Bool.false_or]
  exact d.right _ _ (by intro j hj; simp [splice,hj])

theorem Apart.open_right (d : Apart S g h f) (a : live h) :
    live f ∨ U false g = 0 := by
  by_cases p : ∃ x, g x = false
  · obtain ⟨x,p⟩ := p
    left
    apply positive_live
    have b := V_slice (univ \ S) x f
    rw [d.keep p] at b
    exact (V_positive a).trans b
  have eq : g = flat true := by
    funext x
    exact Bool.eq_true_of_not_eq_false (fun a => p ⟨x,a⟩)
  exact Or.inr (by rw [eq,U_flat]; rfl)

theorem Apart.dead (d : Apart S g h f) (a : ¬live g) :
    U false g * U false h ≤ U false f := by
  obtain ⟨b,t⟩ := flat_of_dead a
  cases b
  · have e : f = h := by
      funext x
      simp [d.law,t,Crown.flat]
    rw [e,t,U_flat]
    simp
  rw [t,U_flat]
  simp

end Direct.Toll
