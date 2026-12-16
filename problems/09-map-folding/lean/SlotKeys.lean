import PositiveWindows

/-! Addressing cells of an expanded positive slot. A neutral block can
belong to either group of the cut. The two cases use the same creases. -/

namespace ThreeRows.Lift

inductive Shape where
  | up | down | test
  deriving DecidableEq, Repr

inductive Piece where
  | upright | reflected | x | y | zx | zy
  deriving DecidableEq, Repr

open Shape Piece

def shape : Piece → Shape
  | upright => up
  | reflected => down
  | _ => test

def group : Piece → Nat
  | y | zy => 1
  | _ => 0

def block : Piece → Block
  | upright => .G
  | reflected => .g
  | x => .X
  | y => .Y
  | zx | zy => .Z

def width (p : Piece) := (block p).south.length

def front (p : Piece) (r : Nat) := r * width p
def back (p : Piece) (r : Nat) := r * width p + (width p - 1)
def firstPage (s : Shape) := if s == up then 1 else 0
def lastPage (s : Shape) := if s == down then 1 else 0

def edges (p : Piece) :=
  (Panel.mk [block p] 0).edges.map fun e =>
    if shape p != up && e.page < 2 then { e with page := 1 - e.page } else e

/-- The order in a triple of terminals, including coincident row groups.
rev is true for a CBA column. -/
def earlier (rev : Bool) (r i t j : Nat) :=
  let rr := if rev then 2-r else r
  let tt := if rev then 2-t else t
  rr < tt ∨ (rr = tt ∧ if r%2 = rev.toNat then i < j else j < i)

instance (b r i t j) : Decidable (earlier b r i t j) := by
  unfold earlier
  dsimp only
  split <;> infer_instance

/-- Master position and position in a tripled column. -/
abbrev Key := Nat × Nat

def key (p : Piece) (a : Nat) : Key :=
  let r := a / width p
  let c := a % width p
  match p with
  | upright => (guardWord.idxOf a, 0)
  | reflected => (guardWord.idxOf ((2-r)*7+c), 0)
  | x | y => (jointWord.idxOf (42*group p+a), 0)
  | zx | zy =>
    let k := if p == zx then 7 else 1
    let col := if c ≤ k then c else if c ≤ k+2 then k else c-2
    let sub := if k ≤ c ∧ c ≤ k+2 then (if r == 1 then k+2-c else c-k) else 0
    (jointWord.idxOf (42*group p + r*14 + col), sub)

def phase (s : Shape) (b : Nat) : Nat :=
  match s with
  | up => guardWord[b]! % 2
  | down => (guardWord[b]! + 1) % 2
  | test =>
    let a := jointWord[b]! % 42
    (a/14 + a%14 + 1) % 2

def encode (s : Shape) (cap i : Nat) (a : Key) :=
  let z := if phase s a.1 == 0 then i else cap - 1 - i
  (a.1*cap + z)*3 + a.2

def place (p : Piece) (cap i : Nat) : Rank := fun a =>
  encode (shape p) cap i (key p a)

def Permitted (p q : Piece) (i j : Nat) :=
  shape p = shape q ∧ (i = j → p = q) ∧
  (i < j → group p ≤ group q) ∧ (j < i → group q ≤ group p)

instance (p q i j) : Decidable (Permitted p q i j) := by unfold Permitted; infer_instance

def Adequate (p q : Piece) (i j : Nat) (u v : Rank) : Prop :=
  (∀ a < 3*width p, ∀ b < 3*width q, u a = v b → i = j ∧ a = b) ∧
  (∀ e ∈ edges p, u e.a < u e.b) ∧
  (∀ e ∈ edges p, ∀ f ∈ edges q, e.page = f.page →
      ¬ (u e.a < v f.a ∧ v f.a < u e.b ∧ u e.b < v f.b)) ∧
  (∀ e ∈ edges p, ∀ r < 3,
      (e.page = firstPage (shape q) → v (front q r) < u e.a ∨ u e.b < v (front q r)) ∧
      (e.page = lastPage (shape q) → v (back q r) < u e.a ∨ u e.b < v (back q r))) ∧
  (∀ r < 3, ∀ t < 3,
      (u (front p r) < v (front q t) ↔ earlier (shape p != up) r i t j) ∧
      (u (back p r) < v (back q t) ↔ earlier (shape p == down) r i t j) ∧
      u (front p r) < v (back q t))

set_option synthInstance.maxSize 4096 in
instance (p q i j u v) : Decidable (Adequate p q i j u v) := by
  unfold Adequate
  infer_instance

def Small (p q : Piece) (i j : Nat) :=
  Adequate p q i j (place p 2 i) (place q 2 j)

instance (p q i j) : Decidable (Small p q i j) := by unfold Small; infer_instance

def Within (p : Piece) :=
  (∀ a < 3*width p, (key p a).1 < 84 ∧ (key p a).2 < 3) ∧
  (∀ e ∈ edges p, e.a < 3*width p ∧ e.b < 3*width p) ∧
  (∀ r < 3, front p r < 3*width p ∧ back p r < 3*width p)

instance (p) : Decidable (Within p) := by unfold Within; infer_instance

set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

theorem within (p : Piece) : Within p := by cases p <;> decide +kernel

end ThreeRows.Lift
