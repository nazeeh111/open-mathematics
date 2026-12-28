import Monotone.Lookahead

/-! Nonuniform depths and arbitrary stopping. Each test records the
values of a potential before the test, a charge and a permitted loss.
Local inequalities transfer to the entire fair experiment. -/
namespace CubeTree.Telescope
open Lookahead

inductive Plan
| halt (value : ℚ)
| ask (value charge loss : ℚ) (l r : Plan)

namespace Plan

def start : Plan → ℚ
| .halt v => v
| .ask v _ _ _ _ => v

def ending : Plan → ℚ
| .halt v => v
| .ask _ _ _ l r => mid l.ending r.ending

def spent : Plan → ℚ
| .halt _ => 0
| .ask _ c _ l r => c + mid l.spent r.spent

def loss : Plan → ℚ
| .halt _ => 0
| .ask _ _ a l r => a + mid l.loss r.loss

def valid : Plan → Prop
| .halt _ => True
| .ask v c a l r =>
    v + c ≤ a + mid l.start r.start ∧ l.valid ∧ r.valid

theorem stopped (w : Plan) (good : w.valid) :
    w.start + w.spent ≤ w.loss + w.ending := by
  induction w with
  | halt v =>
    simp [start,spent,loss,ending]
  | ask v c a l r hl hr =>
    obtain ⟨step,gl,gr⟩ := good
    have h := hl gl
    have k := hr gr
    simp only [start,spent,loss,ending]
    unfold mid at step ⊢
    linarith only [step,h,k]

theorem count (w : Plan) (good : w.valid) {count price cap bad : ℚ}
    (initial : 0 ≤ w.start) (charged : price * count ≤ w.spent)
    (terminal : w.ending ≤ cap) (paid : w.loss ≤ bad) :
    price * count ≤ cap + bad := by
  linarith only [w.stopped good,initial,charged,terminal,paid]

end Plan

/-- Two slots showing the allowance for increasing the horizon and
for accounting for accidental damage to another stored value. -/
theorem update {x old next y other otherL otherR paid lost : ℚ}
    (increase : old ≤ next)
    (useful : next + paid ≤ mid x y)
    (boundedLoss : other ≤ lost + mid otherL otherR) :
    old + other + paid ≤ lost + mid (x+otherL) (y+otherR) := by
  unfold mid at *
  linarith only [increase,useful,boundedLoss]

/-- A control chosen by lookahead on a nearby target would also
give a near optimizer on the primary function. -/
theorem transfer {old best near opt gap noise : ℚ}
    (upper : near ≤ old + noise)
    (lower : best ≤ opt + noise)
    (choice : opt ≤ near + gap) :
    best ≤ old + (gap + 2*noise) := by
  linarith only [upper,lower,choice]

/-- If two nonnegative loss bounds are simultaneous, charge the
forced stopping event on the original probability space. -/
theorem mass {err limit bad early deep overflow : ℚ}
    (prediction : limit ≤ err + (bad + early + deep + overflow)) :
    limit - err - bad - early ≤ deep + overflow := by
  linarith only [prediction]

end CubeTree.Telescope
