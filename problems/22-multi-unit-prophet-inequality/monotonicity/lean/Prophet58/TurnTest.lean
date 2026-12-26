import Prophet58.BandTest

/-! Local arithmetic for a two-slot table. The terminal entry for two
slots has a separately chosen price. Scaling only the ordinates gives
a sharper envelope test at the same probability knots. -/
namespace Prophet58.Turn
open Band

def close (m a b : ℕ) := decide (10^12*a ≤ 10^12*b+massBase m ∧
  10^12*b ≤ 10^12*a+massBase m)

def magnify (t : Tile) : Tile :=
  ⟨t.lo,t.hi,1000*t.top,1000*t.take,1000*t.skip,1000*t.cut⟩

def path (m p d e z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List Tile → List Tile → Bool
  | 0,a,b,x,y,[],[] =>
      decide (x=d ∧ y=e ∧ p ≤ base) &&
      close m (massAt m p) (a+2*b) && close m b (z*base^(m+2))
  | n+1,a,b,x,y,v::vs,w::ws =>
      decide (v.top=x ∧ w.top=y ∧ v.take=0 ∧ w.take=x ∧ v.cut=0 ∧ w.cut=0) &&
      regular m v && regular m w &&
      close m (weight m v) (a+accept m w) && close m (weight m w) b &&
      path m p d e z n (reject m v) (reject m w) v.skip w.skip vs ws
  | _,_,_,_,_,_,_ => false

def check (m p d e z x y h : ℕ) (ts : List Tile) :=
  decide (d ≤ base ∧ ts.length=2*(m+1)) &&
  chain 0 (ts ++ [ending p d]) &&
  chain 0 ((ts ++ [ending p d]).map magnify) &&
  path m p d e z (m+1) 0 (h*base^(m+2)) x y
    (ts.filter lastSlot) (ts.filter firstSlot)

end Prophet58.Turn
