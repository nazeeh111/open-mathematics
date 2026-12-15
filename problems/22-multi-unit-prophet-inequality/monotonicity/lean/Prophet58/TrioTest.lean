import Prophet58.BandTest

/-! Three-choice finite test. Each tagged entry participates in one
stream of fixed remaining capacity and in the ordered list of lines.
The denominator of the beta masses is twice base^(m+4). -/
namespace Prophet58.Trio
open Band (base Tile ending chain total)

abbrev Record := ℕ × Tile
def list (ts : List Record) := ts.map Prod.snd
def row (j : ℕ) (ts : List Record) := list (ts.filter (fun t => t.1 == j))

def massBase (m : ℕ) := 2 * base^(m+4)

def bracket (m p : ℕ) := 2*base^2 + 2*(m+1)*p*base + (m+1)*(m+2)*p^2

def massAt (m p : ℕ) :=
  (m+4)*base*(base-p)^(m+1)*bracket m p

def takeAt (m p : ℕ) :=
  (base-p)^(m+1)*(3*base*bracket m p+(m+1)*(m+2)*(m+3)*p^3)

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
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Tile → List Tile → List Tile → Bool
  | 0, a,b,c,x,y,z, [],[],[] =>
      decide (x=d ∧ y=2*d ∧ z=3*d ∧ p ≤ base) &&
      near m (massAt m p) (a + 2*b + 3*c)
  | n+1, a,b,c,x,y,z, v :: vs,w :: ws,u :: us =>
      decide (v.top=x ∧ w.top=y ∧ u.top=z ∧ v.take=0 ∧ w.take=x ∧ u.take=y) &&
      regular m v && regular m w && regular m u &&
      near m (weight m v) (a+accept m w) &&
      near m (weight m w) (b+accept m u) &&
      near m (weight m u) c &&
      rows m p d n (reject m v) (reject m w) (reject m u) v.skip w.skip u.skip vs ws us
  | _,_,_,_,_,_,_,_,_,_ => false

def verify (m h p d x y : ℕ) (ts : List Record) : Bool :=
  decide (m ≤ 211 ∧ base ≤ h ∧ 2*h ≤ 3*base ∧ d ≤ base ∧
    (list ts).length=3*(m+1) ∧ 100*(m+4)^2*total (list ts) ≤ 13*base) &&
  ts.all (fun v => decide (1 ≤ v.1 ∧ v.1 ≤ 3)) &&
  chain 0 (list ts ++ [ending p d]) &&
  rows m p d (m+1) 0 0 (2*h*base^(m+3)) x y base (row 1 ts) (row 2 ts) (row 3 ts)

def step (m h h' : ℕ) : Bool :=
  decide (100*(m+5)^2*h+38*base ≤ 100*(m+5)^2*h')

end Prophet58.Trio
