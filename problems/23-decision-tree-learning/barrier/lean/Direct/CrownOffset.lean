import Direct.CrownPins

/-! A constant after an exterior change stays constant after any interior change. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {S M : Finset I} {f : Fb I}
  {x : Input I} {k j : I} {b c : Bool}

theorem outer_move (sub : S ⊆ M) (ok : moduleOn f M)
    (a : live (slice f S x)) (h : constOn f S (pin x k b) b) (out : k ∉ M) :
    constOn f M (pin x k b) b := by
  have dead : ¬ live (slice f M (pin x k b)) := by
    intro active
    have eq := ok (pin x k b) x active (slice_live sub a)
    have left : splice M x (pin x k b) = pin x k b := by
      ext i
      by_cases ik : i = k
      · simp [splice,ik,out]
      simp [splice,pin,ik]
    have right : splice M x x = x := by ext i; simp [splice]
    refine value_fixed (c := b) ?_ a
    intro v
    have e := congrFun eq (splice S v x)
    simp only [slice,splice_nest sub,left,right] at e
    exact e.symm.trans (h v)
  intro w
  let y := pin x k b
  have m : splice M y y = y := by ext i; simp [splice]
  have s : splice S y y = y := by ext i; simp [splice]
  rw [terms_common dead w y]
  change f (splice M y y) = b
  rw [m,← s]
  exact h y

theorem second_move (sub : S ⊆ M) (ok : moduleOn f M) (a : live (slice f S x))
    (h : constOn f S (pin x k b) b) (out : k ∉ M) (inside : j ∈ M) :
    constOn f S (pin (pin x k b) j c) b := by
  intro w
  have e : splice M (pin (pin x k b) j c) (pin x k b) = pin (pin x k b) j c := by
    ext i
    by_cases ij : i = j
    · simp [splice,ij,inside]
    simp [splice,ij,pin]
  have p := outer_move sub ok a h out (splice S w (pin (pin x k b) j c))
  simpa only [slice,splice_nest sub,e] using p

theorem pin_commute (x : Input I) (b c : Bool) (ne : k ≠ j) :
    pin (pin x k b) j c = pin (pin x j c) k b := by
  ext i
  by_cases ik : i = k
  · simp [pin,ik,ne]
  simp [pin,ik]

end Direct.Crown
