import Std

/- Finite weighted languages on top-first stacks. -/
namespace ChangingPage

abbrev Word := List Nat
abbrev Weight := Word → Nat

inductive Move where
  | skip
  | push (x : Nat)
  | pop (x : Nat)

def inv : Move → Move
  | .skip => .skip
  | .push x => .pop x
  | .pop x => .push x

def step : Move → Word → Option Word
  | .skip, w => some w
  | .push x, w => some (x :: w)
  | .pop _, [] => none
  | .pop x, y :: w => if x = y then some w else none

theorem reversible (op : Move) (s t : Word) :
    step op s = some t ↔ step (inv op) t = some s := by
  cases op with
  | skip => simp [step, inv, eq_comm]
  | push x =>
    cases t with
    | nil => simp [step, inv]
    | cons y t =>
      by_cases h : x = y <;> simp [step, inv, h, eq_comm]
  | pop x =>
    cases s with
    | nil => simp [step, inv]
    | cons y s =>
      by_cases h : x = y <;> simp [step, inv, h, eq_comm]

/-- The old control displays u on page q, the new control displays v on p. -/
theorem switch (p q : Move) (u v s t : Word) :
    (step p s = some v ∧ step q u = some t) ↔
    (step (inv p) v = some s ∧ step q u = some t) := by
  rw [reversible p s v]

def move (op : Move) (f : Weight) (w : Word) : Nat :=
  match step (inv op) w with
  | none => 0
  | some v => f v

def plus (f g : Weight) : Weight := fun w => f w + g w
def scale (k : Nat) (f : Weight) : Weight := fun w => k * f w
def atom (v : Word) : Weight := fun w => if v = w then 1 else 0

theorem fromOne (op : Move) (s t : Word) :
    move op (atom s) t = if step op s = some t then 1 else 0 := by
  unfold move atom
  have h := reversible op s t
  cases e : step (inv op) t <;> simp [e] at h <;> simp [h, eq_comm]

theorem linear (op : Move) (k : Nat) (f g : Weight) :
    move op (plus (scale k f) g) =
    plus (scale k (move op f)) (move op g) := by
  funext w
  unfold move plus scale
  cases e : step (inv op) w <;> simp [e]

theorem quotient (x y : Nat) (f : Weight) (w : Word) :
    move (.pop x) (move (.push y) f) w = if x = y then f w else 0 := by
  by_cases h : x = y
  · subst y
    simp [move, inv, step]
  · simp [move, inv, step, h, Ne.symm h]

/-- Number of ways contributed by a switch, evaluated at a given new word.
    This checks the sparse rule for one summand, including failed operations. -/
def change (p q : Move) (u v : Word) (f : Weight) : Weight :=
  fun t => if step q u = some t then move p f v else 0

theorem switchWeight (p q : Move) (u v s t : Word) :
    change p q u v (atom s) t =
      if step p s = some v ∧ step q u = some t then 1 else 0 := by
  simp only [change, fromOne]
  split <;> simp_all

/-- A subdivided compatibility rectangle contained in equality is diagonal. -/
theorem splice {α σ : Type} (state : α → σ)
    (valid : α → α → Prop) (diag : ∀ x y, valid x y ↔ x = y)
    (join : ∀ x y, state x = state y → valid x y) :
    ∀ x y, state x = state y → x = y :=
  fun x y h => (diag x y).mp (join x y h)

end ChangingPage
