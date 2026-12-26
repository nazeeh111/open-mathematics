import Prophet58.AffinePricing

/-! An integer check with a free endpoint a and a second endpoint q.
The price per rejection is s/1000 times the excess above a.
The paid column is the same column used for the free comparison. -/
namespace Prophet58.Margin.Offer
open Affine.Grid

def debit (a q s : ℕ) := (q-a)*s*1000

def step (d : Data) (q s prior current i : ℕ) : Bool :=
  let v := d.left i
  let w := q*read d.jumps i
  let l := i*T-d.R*v
  let r := i*T+d.R*w-d.R*T
  let c := read current i
  decide (r ≤ i*T) &&
    decide (w*Data.interpolate current l + v*Data.interpolate prior r ≤
      (v+w)*T*c + v*T*debit d.a q s)

def table (d : Data) (q s : ℕ) : Bool :=
  decide (d.q = d.a) && decide (d.a < q) && decide (q < P) && d.certificate &&
    scan (fun b => scan (step d q s (d.row b) (d.row (b+1))) (d.last+1)) d.n

def quoteTest (k m a q s root c : ℕ) : Bool :=
  let j := m+1
  let d := den k j
  let f := den (k+1) j
  let b := s*(P-a)
  decide (1000*d*f*root + b*((k+1)*P*d*filled (k+1) q j+(k+m+3)*a*f*filled k a j)
    ≤ 1000*d*f*c + b*((k+1)*P*d*filled (k+1) a j+(k+m+3)*a*f*filled k q j))

def check (k m l q s c : ℕ) (d : Data) : Bool :=
  decide (d.n=m+1) && decide (4 ≤ l) && decide (4 ≤ m+2) &&
    margin l (m+2) c && price (k+1) (m+2) q c && table d q s &&
    quoteTest k m d.a q s d.root c

end Prophet58.Margin.Offer
