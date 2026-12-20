import Std

namespace FourFlows

abbrev Value := Bool × Bool

/-- A 3-cycle on the nonzero values of the Klein group. -/
def rotate (u : Value) : Value := (u.2, u.1 ^^ u.2)

theorem fixedZero (u : Value) (h : rotate u = u) : u = (false,false) := by
  obtain ⟨x,y⟩ := u
  cases x <;> cases y <;> first | rfl | contradiction

/-- Two evaluations on independently extendible cap flows must both
    vanish if they always agree and the first admits colour rotation. -/
theorem caps {A B : Type} (p : A → Value) (q : B → Value)
    (a : A) (b : B) (mix : ∀ x y, p x = q y)
    (symm : ∀ x, ∃ y, p y = rotate (p x)) :
    (∀ x, p x = (false,false)) ∧ (∀ y, q y = (false,false)) := by
  have h (x : A) : p x = (false,false) := by
    obtain ⟨y,e⟩ := symm x
    apply fixedZero
    rw [← e,mix y b,mix x b]
  exact ⟨h,fun y => (mix a y).symm.trans (h a)⟩

section

variable {X : Type} (add : X → X → X)
def Linear (f : X → Bool) : Prop := ∀ x y, f (add x y) = (f x ^^ f y)

/-- The carrier X is the binary cycle space and add is its addition. -/
theorem factor (t u : X → Bool) (ht : Linear add t) (hu : Linear add u)
    (w : X) (hw : t w = true) (hk : ∀ x, t x = false → u x = false) :
    (∀ x, u x = false) ∨ (∀ x, u x = t x) := by
  have eq (x : X) (h : t x = true) : u x = u w := by
    have hz := hk (add x w) (by rw [ht x w,h,hw]; rfl)
    rw [hu] at hz
    cases h1 : u x <;> cases h2 : u w <;> simp_all only [Bool.xor_self,
      Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.true_eq_false]
  cases he : u w
  · left
    intro x
    cases h : t x with
    | false => exact hk x h
    | true => exact (eq x h).trans he
  · right
    intro x
    cases h : t x with
    | false => exact hk x h
    | true => exact (eq x h).trans he

/-- Conditional forced-star theorem. A and B are the actual two sets
    of four-flows on the capped bags. The other two types consist of
    their binary cycle vectors. fa and fb evaluate the restricted
    star on four-flows and sa and sb on a single cycle vector. -/
theorem forceAtMostOne {A B U V : Type}
    (t u : X → Bool) (ht : Linear add t) (hu : Linear add u)
    (w : X) (hw : t w = true)
    (fa : A → Value) (fb : B → Value) (sa : U → Bool) (sb : V → Bool)
    (a : A) (b : B) (mix : ∀ x y, fa x = fb y)
    (symm : ∀ x, ∃ y, fa y = rotate (fa x))
    (smallA : (∀ x, fa x = (false,false)) → ∀ y, sa y = false)
    (smallB : (∀ x, fb x = (false,false)) → ∀ y, sb y = false)
    (cut : ∀ x, t x = false → ∃ r s, u x = (sa r ^^ sb s)) :
    (∀ x, u x = false) ∨ (∀ x, u x = t x) := by
  obtain ⟨h,k⟩ := caps fa fb a b mix symm
  refine factor add t u ht hu w hw ?_
  intro x hx
  obtain ⟨r,s,e⟩ := cut x hx
  rw [e,smallA h r,smallB k s]
  rfl

end

/-- At a split, the two residual degree parities agree precisely when
    there is a unique admissible bit on the joining edge. -/
theorem splitBit (x y : Bool) :
    (x ^^ y) = false ↔
    ∃ t, ((x ^^ t) = false ∧ (y ^^ t) = false) ∧
      ∀ s, (x ^^ s) = false → (y ^^ s) = false → s = t := by
  cases x <;> cases y <;> decide

theorem twoPerLabel (a b c : Nat) (h : 1 ≤ a+b+c)
    (ab : (a+b)%2 = 0) (bc : (b+c)%2 = 0) :
    2 ≤ a+b+c := by omega

theorem capSize (oNew oOld oddInBag capped : Nat)
    (base : oOld ≤ 14) (split : oNew ≤ oOld+2)
    (even : oNew%2 = 0) (other : oddInBag + 9 ≤ oNew)
    (one : capped ≤ oddInBag+1)
    (both : oOld+2 = oNew → capped+1 = oddInBag) :
    capped ≤ 6 := by omega

end FourFlows
