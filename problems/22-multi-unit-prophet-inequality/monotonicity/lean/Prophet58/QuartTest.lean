import Prophet58.BandTest

/-! A common ordered partition for the four states in each time column.
All tail integrals have denominator 6 * base^(m+5). -/
namespace Prophet58.Quart
open Band (base Tile ending chain total)

abbrev Record := ℕ × Tile
def list (ts : List Record) := ts.map Prod.snd
def row (j : ℕ) (ts : List Record) := list (ts.filter (fun t => t.1 == j))

def massBase (m : ℕ) := 6*base^(m+5)
def bracket (m p : ℕ) :=
  6*base^3 + 6*(m+1)*p*base^2 + 3*(m+1)*(m+2)*p^2*base + (m+1)*(m+2)*(m+3)*p^3

def massAt (m p : ℕ) := (m+5)*base*(base-p)^(m+1)*bracket m p
def takeAt (m p : ℕ) :=
  (base-p)^(m+1)*(4*base*bracket m p+(m+1)*(m+2)*(m+3)*(m+4)*p^4)

def weight (m : ℕ) (v : Tile) := massAt m v.lo - massAt m v.hi
def accept (m : ℕ) (v : Tile) := takeAt m v.lo - takeAt m v.hi
def reject (m : ℕ) (v : Tile) := weight m v - accept m v

def regular (m : ℕ) (v : Tile) : Bool :=
  decide (v.lo ≤ v.hi ∧ v.hi ≤ base ∧ v.top ≤ base ∧
    massAt m v.hi ≤ massAt m v.lo ∧ takeAt m v.hi ≤ takeAt m v.lo ∧
    accept m v ≤ weight m v ∧ 4*weight m v ≤ 5*massBase m)

def near (m p q : ℕ) : Bool :=
  decide (10^10*p ≤ 10^10*q+massBase m ∧ 10^10*q ≤ 10^10*p+massBase m)

def rows (m p d : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
      List Tile → List Tile → List Tile → List Tile → Bool
  | 0, a,b,c,e,x,y,z,r, [],[],[],[] =>
      decide (x=d ∧ y=2*d ∧ z=3*d ∧ r=4*d ∧ p ≤ base) &&
      near m (massAt m p) (a + 2*b + 3*c + 4*e)
  | n+1, a,b,c,e,x,y,z,r, v :: vs,w :: ws,u :: us,t :: ts =>
      decide (v.top=x ∧ w.top=y ∧ u.top=z ∧ t.top=r ∧
        v.take=0 ∧ w.take=x ∧ u.take=y ∧ t.take=z) &&
      regular m v && regular m w && regular m u && regular m t &&
      near m (weight m v) (a+accept m w) &&
      near m (weight m w) (b+accept m u) &&
      near m (weight m u) (c+accept m t) &&
      near m (weight m t) e &&
      rows m p d n (reject m v) (reject m w) (reject m u) (reject m t)
        v.skip w.skip u.skip t.skip vs ws us ts
  | _,_,_,_,_,_,_,_,_,_,_,_,_ => false

def verify (m h p d x y z : ℕ) (ts : List Record) : Bool :=
  decide (m ≤ 114 ∧ base ≤ h ∧ 2*h ≤ 3*base ∧ d ≤ base ∧
    (list ts).length=4*(m+1) ∧ 25*(m+5)^2*total (list ts) ≤ 6*base) &&
  ts.all (fun v => decide (1 ≤ v.1 ∧ v.1 ≤ 4)) &&
  chain 0 (list ts ++ [ending p d]) &&
  rows m p d (m+1) 0 0 0 (6*h*base^(m+4)) x y z base
    (row 1 ts) (row 2 ts) (row 3 ts) (row 4 ts)

end Prophet58.Quart
