import Lean

namespace StrongExchange

def pair (a b x : C) := x = a ∨ x = b

def exchange [DecidableEq C] (a b : C) (flag : Bool) (x : C) :=
  if flag then (if x = a then b else if x = b then a else x) else x

private theorem reflects [DecidableEq C] {a b x y : C} {f : Bool}
    (h : exchange a b f x = exchange a b f y) : x = y := by
  cases f <;> grind [exchange]

private theorem newEquality [DecidableEq C] {a b x y : C} {f g : Bool}
    (h : exchange a b f x = exchange a b g y) (ne : x ≠ y) :
    pair a b x ∧ pair a b y := by
  cases f <;> cases g <;> grind [exchange, pair]

def Proper (inc : E → E → Prop) (col : E → C) :=
  ∀ x y, inc x y → col x ≠ col y

def Star (window : E → E → E → E → Prop) (col : E → C) :=
  ∀ x y z w, window x y z w → col x = col z → col y ≠ col w

/-- Incidence is adjacency of distinct edge IDs. Use the oriented simple
four-edge paths and four-cycles as windows. The closure condition says
the switch flag is constant on each connected two-color component.
Local strongness is needed only at opposite positions in a touched window. -/
theorem exchange_safe [DecidableEq C] (col : E → C) (a b : C) (f : E → Bool)
    (inc : E → E → Prop) (window : E → E → E → E → Prop)
    (chain : ∀ x y z w, window x y z w → inc x y ∧ inc y z ∧ inc z w)
    (closed : ∀ x y, inc x y → pair a b (col x) → pair a b (col y) → f x = f y)
    (strong : ∀ x y z w, window x y z w →
      (f x = true ∨ f y = true ∨ f z = true ∨ f w = true) →
      col x ≠ col z ∧ col y ≠ col w)
    (hp : Proper inc col) (hs : Star window col) :
    Proper inc (fun x => exchange a b (f x) (col x)) ∧
    Star window (fun x => exchange a b (f x) (col x)) := by
  constructor
  · intro x y adj eq
    dsimp only at eq
    obtain ⟨px,py⟩ := newEquality eq (hp x y adj)
    rw [closed x y adj px py] at eq
    exact hp x y adj (reflects eq)
  · intro x y z w win xz yw
    dsimp only at xz yw
    by_cases touched : f x = true ∨ f y = true ∨ f z = true ∨ f w = true
    · obtain ⟨nxz,nyw⟩ := strong x y z w win touched
      obtain ⟨px,pz⟩ := newEquality xz nxz
      obtain ⟨py,_⟩ := newEquality yw nyw
      obtain ⟨xy,yz,_⟩ := chain x y z w win
      rw [closed x y xy px py, closed y z yz py pz] at xz
      exact nxz (reflects xz)
    · simp only [not_or, Bool.not_eq_true] at touched
      obtain ⟨fx,fy,fz,fw⟩ := touched
      exact hs x y z w win (by simpa [fx,fz,exchange] using xz)
        (by simpa [fy,fw,exchange] using yw)

#print axioms exchange_safe
end StrongExchange
