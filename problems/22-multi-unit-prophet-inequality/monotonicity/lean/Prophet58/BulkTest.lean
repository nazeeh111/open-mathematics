import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

/-! An integer certificate for a symmetric concave function on [0,1].
No assumptions on the order of the weights or their total number. -/
namespace Prophet58.Bulk

def width : ℕ := 400
def scale : ℕ := 1000000000000

structure Weight where
  index : ℕ
  mass : ℕ

def raw (i : ℕ) : List Weight → ℕ
  | [] => 0
  | v :: vs => v.mass*(i-v.index)^2 + raw i vs

def speed : List Weight → ℕ
  | [] => 0
  | v :: vs => v.mass*(width-v.index) + speed vs

def active (i : ℕ) : List Weight → ℕ
  | [] => 0
  | v :: vs => (if v.index ≤ i then v.mass else 0) + active i vs

def curvature (vs : List Weight) (i : ℕ) := decide (
  5*scale^2*width^2+40*raw (i+1) vs*active i vs ≤
    16*scale*width^2*active i vs)

def check (vs : List Weight) :=
  decide (5*raw width vs < 2*scale*width^2 ∧ speed vs ≤ scale*width) &&
    (List.range width).all (curvature vs)

end Prophet58.Bulk
