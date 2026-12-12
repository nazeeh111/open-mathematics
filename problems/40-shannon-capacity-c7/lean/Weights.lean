import Pieces

namespace Seven
variable {p : Palette} {d e : Nat}

/-- Record the arithmetic at a single node without expanding its language. -/
def Weighs (x : Piece p d) (k : Nat) : Prop := x.weight = k

theorem product_weight {x : Piece p d} {y : Piece p e} {a b : Nat}
    (hx : Weighs x a) (hy : Weighs y b) : Weighs (tile x y) (a*b) := by
  change x.weight * y.weight = _
  unfold Weighs at hx hy
  rw [hx,hy]

theorem union_weight {x y : Piece p d} {a b : Nat} (h : Sep x y)
    (hx : Weighs x a) (hy : Weighs y b) : Weighs (glue x y h) (a+b) := by
  change x.weight + y.weight = _
  unfold Weighs at hx hy
  rw [hx,hy]

end Seven
