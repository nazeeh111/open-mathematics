import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

/-!
Integer tests for the two-choice infima at a fixed horizon m+3.
A tile describes one assigned interval, three Bellman entries and
a downward correction to the line. The two orders needed are the
left-to-right order and the order of decreasing rejection budgets.
-/

namespace Prophet58.Band

def base : ℕ := 10000000000000000

structure Tile where
  lo : ℕ
  hi : ℕ
  top : ℕ
  take : ℕ
  skip : ℕ
  cut : ℕ

def ending (p d : ℕ) : Tile := ⟨p,base,d,0,0,0⟩

def lastSlot (t : Tile) := t.take == 0
def firstSlot (t : Tile) := !lastSlot t

def massBase (m : ℕ) := base^(m+3)

def massAt (m p : ℕ) :=
  (m+3)*(base+(m+1)*p)*base*(base-p)^(m+1)

def takeAt (m p : ℕ) :=
  (2*base^2+2*(m+1)*p*base+(m+1)*(m+2)*p^2)*(base-p)^(m+1)

def weight (m : ℕ) (v : Tile) := massAt m v.lo - massAt m v.hi
def accept (m : ℕ) (v : Tile) := takeAt m v.lo - takeAt m v.hi
def reject (m : ℕ) (v : Tile) := weight m v - accept m v

def regular (m : ℕ) (v : Tile) : Bool :=
  decide (v.lo ≤ v.hi ∧ v.hi ≤ base ∧ v.top ≤ base ∧
    massAt m v.hi ≤ massAt m v.lo ∧ takeAt m v.hi ≤ takeAt m v.lo ∧
    accept m v ≤ weight m v ∧ 4*weight m v ≤ 5*massBase m)

def near (m p q : ℕ) : Bool :=
  decide (10^10*p ≤ 10^10*q+massBase m ∧ 10^10*q ≤ 10^10*p+massBase m)

def level (v w : Tile) (p : ℕ) : Bool :=
  decide (10^12*(v.top*base + w.cut*base + w.take*p + w.skip*(base-p)) ≤
     10^12*(w.top*base + v.cut*base + v.take*p + v.skip*(base-p)) + 3*base^2)

def link (v : Tile) : List Tile → Bool
  | [] => true
  | w :: _ => level v w 0 && level v w v.hi && level w v v.hi && level w v base

def chain : ℕ → List Tile → Bool
  | p, [] => p == base
  | p, v :: vs => decide (p=v.lo ∧ p ≤ v.hi ∧ v.hi ≤ base) &&
      link v vs && chain v.hi vs

def rows (m p d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List Tile → List Tile → Bool
  | 0,a,b,x,y,[],[] => decide (x=d ∧ y=2*d ∧ p ≤ base) &&
      near m (massAt m p) (a+2*b)
  | n+1,a,b,x,y,v :: vs,w :: ws =>
      decide (v.top=x ∧ w.top=y ∧ v.take=0 ∧ w.take=x) &&
      regular m v && regular m w &&
      near m (weight m v) (a+accept m w) && near m (weight m w) b &&
      rows m p d n (reject m v) (reject m w) v.skip w.skip vs ws
  | _,_,_,_,_,_,_ => false

def total : List Tile → ℕ
  | [] => 0
  | t :: ts => t.cut+total ts

def verify (m h p d x : ℕ) (ts : List Tile) : Bool :=
  decide (2 ≤ m ∧ m ≤ 252 ∧ base ≤ h ∧ 2*h ≤ 3*base ∧ d ≤ base ∧
    ts.length=2*(m+1) ∧ 100*(m+3)^2*total ts ≤ 23*base) &&
  chain 0 (ts ++ [ending p d]) &&
  rows m p d (m+1) 0 (h*base^(m+2)) x base
    (ts.filter lastSlot) (ts.filter firstSlot)

def step (m h h' : ℕ) : Bool :=
  decide (100*(m+4)^2*h+38*base ≤ 100*(m+4)^2*h')

end Prophet58.Band
