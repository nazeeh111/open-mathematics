import Std

namespace FourFlows.Budget

/-- Integer form of the deficiency, dimensions in the proof of Lemma 4.2. -/
theorem excess (p m r k j b : Nat) (e : Int)
    (positive : 2*r + 1 ≤ m+p) (rank : r+k = p+1+j)
    (degree : (2: Int)*p + b = 4*k+e)
    (charge : (2: Int)*(m+(p:Int) -2*r)+4 ≤ b) :
    6 ≤ b ∧ e+6+4*j ≤ b+(2:Int)*m := by omega

/-- The host lower bound from the minimal subtree and the branch labels. -/
theorem host (m q visit deg branches : Nat)
    (tree : deg + 2 ≤ 2*m) (marked : 3*m+q ≤ deg+branches)
    (twice : 2*branches ≤ visit) : 4+2*m+2*q ≤ visit := by omega

theorem zeroRank (n p m b q e o h : Nat)
    (cost : 7*b + 7*m + p ≤ n + 2*q)
    (upper : e+6 ≤ b+2*m)
    (hostBound : 2*m+2*q ≤ e)
    (parity : o + 2*m+2*q ≤ b+e)
    (incidences : 3*b+4+2*m+2*q ≤ 2*p)
    (splits : h+2 ≤ o+2*m) (forced : 16 ≤ h) :
    b + m ≥ 12 ∧ 101 ≤ n := by omega

/-- Compare squares after clearing denominators in the product estimate
    for at most seven active groups. -/
theorem strictProduct (z : Nat) (hz : z ≤ 7) :
    2^z * ((7-z)*(7-z)) < 256 := by
  have h : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst z <;> decide

theorem plane (z : Nat) (hz : z ≤ 5) :
    (z ≤ 3 ∧ 6-z < 16-4*z) ∨ (4 ≤ z ∧ 6-z < 2*(6-z)) := by omega

/-- Cost of the groups of projected rank one in a single block.
    q of these have size five. All others have size at least seven. -/
theorem disjointVisits (b p n m z q : Nat)
    (order : 7*b + p + 5*m + 2*(z-q) ≤ n)
    (incidences : 3*b + 4*q ≤ 2*p) :
    17*b + 10*m + 4*z ≤ 2*n := by omega

/-- The hypotheses express the three-group and six-group consequences
    of Lemma 6.3 and the disjoint charges. -/
theorem positiveRank (n b m j a : Nat)
    (few : n ≤ 90) (base : 6 ≤ b) (pos : 0 < j)
    (groups : a ≤ m) (cost : 17*b+10*m ≤ 2*n)
    (three : a ≤ 7 → 17*b + 10*m + 12 ≤ 2*n)
    (six : a ≤ 6 → 2 ≤ j → a = 6 ∧ 17*b + 10*m + 24 ≤ 2*n) :
    j = 1 ∧ m ≤ 6 := by omega

/-- Parameters once the projected active groups share one line. -/
structure One where
  n : Nat
  p : Nat
  m : Nat
  b : Nat
  a : Nat
  q : Nat
  d : Nat
  other : Nat
  low : 6 ≤ b
  act : 4 ≤ a
  incl : a ≤ m
  sizes : 7*b+7*a+5*(m-a)+p ≤ n+2*q
  degree : 2*a+2*q ≤ d
  sum : 3*b + d + other = 2*p
  high : d+6 ≤ b+2*m
  evenMin : other=0 ∨ 4 ≤ other

theorem singleCost (x : One) : 8*x.b+3+8*x.a+4*(x.m-x.a) ≤ x.n := by
  cases x
  dsimp only
  omega

theorem singleCases (x : One) (few : x.n ≤ 90) :
    x.b=6 ∧ x.a=4 ∧ (x.m=4 ∨ x.m=5) ∧
      (x.m=4 ∨ x.q=1 ∨ (x.q=0 ∧ x.p ≤ 15 ∧ x.other ≤ 4)) := by
  have h := singleCost x
  cases x
  simp_all only
  omega

/-- Count the odd degrees outside the b nonhosts using even minima.
    Any odd degree above four uses a vertex and at least one extra
    incidence. -/
theorem singleOdd (x : One) (o extra count : Nat) (few : x.n ≤ 90)
    (degreeSum : x.other = 4*count+extra)
    (allow : x.d+extra+6 ≤ x.b+2*x.m)
    (each : o ≤ x.b + x.d%2 + count)
    (pay : o ≤ x.b + x.d%2 + extra)
    (contains : x.b ≤ o) : o = 6 := by
  have h := singleCases x few
  cases x
  simp_all only
  omega

theorem residual (n b o : Nat)
    (order : 17*b ≤ 2*n) (odd : o+6 ≤ 2*b) (n90 : n ≤ 90) :
    b ≤ 10 ∧ o ≤ 14 := by omega

theorem privateBound (n s : Nat) (cost : 15+9*7+s ≤ n) (n90 : n ≤ 90) :
    s+3 ≤ 15 := by omega

theorem firstEven (n : Nat) (cost : 15+10*7 ≤ n) (parity : n%2 = 0) :
    86 ≤ n := by omega

theorem oddTriple (n s t : Nat) (order : n=s+t+3) (odd : n%2=1)
    (shore : s%2=1) : t%2=1 ∧ 2+s/2+t/2=n/2 := by omega

end FourFlows.Budget
