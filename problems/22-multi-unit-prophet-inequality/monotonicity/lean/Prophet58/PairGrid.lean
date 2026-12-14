import Mathlib.Data.Nat.Basic

/-! Local arithmetic for the two potentials. The i-th piece gives
increases in A and B, scaled by (1024 S)^2. -/
namespace Prophet58.Pair

structure Piece where
  index : ℕ
  last : ℕ
  first : ℕ
  da : ℕ
  db : ℕ

def S : ℕ := 1000000
def W : ℕ := (1024*S)^2

def residual (n z c : ℕ) := (1024*S - (S+z)*n)^2 - c

def slope (n z c d : ℕ) : Bool :=
  let r := residual n z c
  decide (z < 256*S ∧ n*(256*S+z)^128 ≤ 1024*(256*S-z)^128 ∧
    r * (23*W+25*r) ≤ 10*1024*W*d)

def test (i a b : ℕ) (v : Piece) : Bool :=
  decide (v.index=i ∧ a≤b ∧ v.da≤v.db) &&
    slope (i-6) v.last a v.da && slope (i-4) v.first (b-a) v.db

def validate (i a b : ℕ) : List Piece → Bool
  | [] => false
  | [v] => test i a b v && decide (v.db=0 ∧ b*2000 ≤ 727*W)
  | v :: w :: vs => test i a b v && validate (i+1) (a+v.da) (b+v.db) (w :: vs)

end Prophet58.Pair
