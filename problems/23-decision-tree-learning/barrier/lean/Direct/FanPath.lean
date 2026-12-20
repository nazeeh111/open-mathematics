import Direct.FanCut
import Direct.FanTree

/-! The canonical complex value of a read-once-along-paths tree. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type}

/-- Complex interpolation of the actual decision procedure. -/
def interp (x : Point I) : DT I → ℂ
  | .leaf b => digit b
  | .ask i l r => (1-x i)*interp x l + x i*interp x r

theorem interp_bool (x : Input I) (t : DT I) :
    interp (bits x) t = digit (t.run x) := by
  induction t with
  | leaf b => rfl
  | ask i l r hl hr =>
    rw [interp,UniformBarrier.Tree.run,hl,hr]
    cases e : x i <;> simp [bits,e]

variable [DecidableEq I]

def area : DT I → Finset I
  | .leaf _ => ∅
  | .ask i l r => insert i (area l ∪ area r)

theorem outside (t : DT I) (i : I) : i ∉ area t ↔ avoids i t := by
  induction t with
  | leaf b => simp [area,avoids]
  | ask j l r hl hr => simp [area,avoids,not_or,hl,hr]

theorem locality (t : DT I) (x y : Point I)
    (h : ∀ i ∈ area t, x i = y i) : interp x t = interp y t := by
  induction t with
  | leaf b => rfl
  | ask i l r hl hr =>
    rw [interp,interp,h i (by simp [area]),
      hl (fun j hj => h j (by simp [area,hj])),
      hr (fun j hj => h j (by simp [area,hj]))]

theorem untouched (t : DT I) (x : Point I) (i : I) (c : ℂ) (h : avoids i t) :
    interp (Function.update x i c) t = interp x t := by
  apply locality
  intro j hj
  exact Function.update_of_ne (show j ≠ i from fun e => ((outside _ _).mpr h) (e ▸ hj)) _ _

theorem multi {t : DT I} (h : fresh t) : flat (fun x => interp x t) := by
  induction t with
  | leaf b =>
    intro x i
    simp only [interp]
    ring
  | ask j l r hl hr =>
    rw [fresh] at h
    intro x i
    simp only [interp]
    by_cases e : j = i
    · subst i
      rw [untouched l x _ _ h.1,untouched l x _ _ h.1,untouched r x _ _ h.2.1,
        untouched r x _ _ h.2.1,Function.update_self,Function.update_self]
      ring
    have a := hl h.2.2.1 x i
    have d := hr h.2.2.2 x i
    dsimp only at a d
    rw [Function.update_of_ne e,Function.update_of_ne e,a,d]
    ring

/-- Realizable values are witnessed by safe raw inputs, without
any claim about continuous extrema. -/
def hits (t : DT I) (a : ℂ) := ∃ x, (∀ i, safe (x i)) ∧ interp x t = a

end Direct.Fan
