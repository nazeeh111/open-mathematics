import Prophet58.Ledger

/-!
A second kernel check for Table 1, covering the continuous regions by
closed strips. All fields are natural numbers. In a D region, h = 0
denotes no upper endpoint on D. In an S region a is the lower rejection
budget. The normalized time and space bounds use the given integer
outputs at denominator 2^36.
-/

namespace Prophet58.Ledger

structure Band where
  id : ℕ
  large : Bool
  l : ℕ
  h : ℕ
  a : ℕ
  b : ℕ
  loss : ℕ
  root : ℕ
  correction : ℕ
  bill : ℕ
  gap : ℕ

def H : ℕ := 68719476736

def Band.total (x : Band) := x.root + x.correction + x.bill

/-- The coefficient of the radical in the S regions is positive.
Here d²=h/(a(a+h)), e²=a/(h(a+h)), where h is the upper capacity. -/
def sBound (x : Band) : Bool :=
  let k := x.h
  let m := x.a
  let v := k*m*(k+m)
  let lhs := (15250-tau x.l)*v
  let rhs := 1500*m*m+10000*k*m+10300*k*k
  decide (rhs ≤ lhs) &&
    decide ((x.loss*(100000*v)-S*(lhs-rhs))^2*(k*(m+k)) ≤
      (S*(11750*v))^2*m)

/-- In a D region use d² = w/q and e = r/t. The remaining radical
has a negative coefficient, so the difference must be nonnegative. -/
def dBound (x : Band) : Bool :=
  let useB := x.b*3001 ≤ 1000*x.l^2
  let w := if useB then x.b^2 else x.b
  let q := if useB then (1000*x.l)^2 else 3001000
  let r := if x.h = 0 then 0 else 1000-x.b
  let t := if x.h = 0 then 1 else 1000*x.h
  let lhs := S*(15250*t+11750*r)*t*q
  let rhs := S*(1500*r*r*q+10300*w*t*t)+100000*x.loss*t*t*q
  decide (rhs ≤ lhs) && decide ((10000*S*r*t)^2*w*q ≤ (lhs-rhs)^2)

def checkBand (x : Band) : Bool :=
  decide (x.loss = 1024*x.total+x.gap) && decide (S ≤ 1000*x.gap) &&
    if x.large then
      decide (24 ≤ x.l) && (decide (x.l < x.h) || decide (x.h=0)) &&
      decide (x.h ≤ 90) && decide (x.a < x.b) && decide (x.b ≤ 1000) && dBound x
    else
      decide (1 ≤ x.l) && decide (x.l ≤ x.h) && decide (x.h ≤ 720) &&
      (decide (x.a = 3001) || decide (x.a = 6001)) && decide (x.b=0) && sBound x

def smallBand (k : ℕ) (x : Band) : Bool :=
  !x.large && decide (x.l ≤ k) && decide (k ≤ x.h) &&
    decide (x.a ≤ if k ≤ 15 then 6001 else 3001)

/-- Try to enlarge [0,p] in the coordinate 1000*a, for D in [j,j+1]. -/
def connects (j p : ℕ) (x : Band) : Bool :=
  x.large && decide (x.l ≤ j) && decide (j+1 ≤ x.h) && decide (x.a ≤ p)

def reach (j : ℕ) : ℕ → List Band → ℕ
  | p,[] => p
  | p,x::xs => reach j (if connects j p x then max p x.b else p) xs

def through (j : ℕ) (xs : List Band) :=
  decide (1000*min 3001 ((j+1)^2) ≤ 3001*reach j 0 xs)

def unlimited (x : Band) :=
  x.large && decide (x.l=90) && decide (x.h=0) && decide (x.a=0) && decide (x.b=1000)

def allBands (xs : List Band) : Bool :=
  xs.all checkBand &&
  (List.range 720).all (fun i => xs.any (smallBand (i+1))) &&
  (List.range 66).all (fun i => through (i+24) xs) && xs.any unlimited

theorem band_tests {xs : List Band} (h : allBands xs = true) :
    (∀ x ∈ xs, checkBand x = true) ∧
    (∀ k, 1 ≤ k → k ≤ 720 → ∃ x ∈ xs, smallBand k x = true) ∧
    (∀ j, 24 ≤ j → j < 90 → 1000*min 3001 ((j+1)^2) ≤ 3001*reach j 0 xs) ∧
    ∃ x ∈ xs, unlimited x = true := by
  simp only [allBands,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_range,through,decide_eq_true_eq] at h
  refine ⟨h.1.1.1,?_,?_,h.2⟩
  · intro k h1 h2
    have hh := h.1.1.2 (k-1) (by omega)
    rw [Nat.sub_add_cancel h1] at hh
    exact hh
  · intro j h1 h2
    have hh := h.1.2 (j-24) (by omega)
    rw [Nat.sub_add_cancel h1] at hh
    exact hh

end Prophet58.Ledger
