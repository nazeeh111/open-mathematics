import Std

namespace Boundary.EvenGirth

/-- The set of chosen representatives spans.  Outside any subfamily
    only one of them is used per remaining index. -/
theorem maximal (total sub rank subRank mu nu : Nat)
    (deficit : total + 2*nu = rank + mu)
    (covered : rank + sub ≤ subRank + total) :
    sub + 2*nu ≤ subRank + mu := by omega

theorem parity (total rank mu nu : Nat)
    (formula : total + 2*nu = rank + mu)
    (even : mu % 2 = 0) (failure : rank < total) :
    rank + 2 ≤ total := by omega

/-- Costs are counted in halves. If l is at least six, the
    lower bound on the number of occupied ports is sharp. -/
theorem saturation (l z P d : Nat)
    (length : 6 ≤ l) (critical : 0 < d)
    (payments : 2+2*d ≤ P) (cap : P ≤ 1+2*z)
    (ports : (l-4)*z + 2*P ≤ 2*l) :
    z=2 ∧ P=4 ∧ d=1 ∧ (l-4)*z + 2*P = 2*l := by
  have two : 2 ≤ z := by omega
  have many := Nat.mul_le_mul_left (l-4) two
  have small : z ≤ 2 := by
    apply Classical.byContradiction
    intro more
    have bound := Nat.mul_le_mul_left (l-4) (show 3 ≤ z by omega)
    omega
  omega

theorem shape (b g t a k v c l : Nat)
    (traffic : b+v+t=k) (ports : c ≤ g) (indirect : g ≤ c+t)
    (edges : a ≤ v) (cut : l+4 ≤ b+g+2*a)
    (tight : c+2*k = l+4) : b=0 ∧ t=0 ∧ a=k ∧ v=k ∧ g=c := by omega

theorem sixCases (z P r d : Nat)
    (repeated : r ≤ 3) (critical : 0 < d)
    (payments : 2+2*d ≤ P) (bound : 2*P+2*z ≤ 12)
    (cap : P ≤ r+2*z) :
    d=1 ∧ 1 ≤ z ∧ (P=4 ∨ (P=5 ∧ r=3 ∧ z=1)) := by omega

/-- At equality, even allowing a disjoint matching of nonoriginal
    edges, a component treated at one centre fits the allowance. -/
theorem oneCentre (v edges matching : Nat) (few : v ≤ 5)
    (girth : edges ≤ 6) (disjoint : 2*matching ≤ v) :
    2*(edges+matching) ≤ 16 := by omega

theorem noWaste (allowance visits needed : Nat)
    (used : allowance + 8*visits = needed) (reordered : needed ≤ allowance) :
    visits=0 := by omega

theorem smallRegion (s c b k : Nat)
    (size : 3 ≤ s) (loc : c ≤ s) (load : k ≤ 3)
    (forest : 2*s+2 ≤ b) (cut : b ≤ c+2*k) :
    s ≤ 4 ∧ b < 2*s+4 ∧ 4 ≤ b-c-1 := by omega

theorem contactBound (c b k w t v g a : Nat)
    (degree : 10 ≤ b+g+2*a) (charge : k+w=4)
    (visits : k=b+v+t) (paths : a ≤ v) (port : g ≤ c+t) :
    b+2+2*w ≤ c := by omega

structure Entry where
  cross : Nat
  direct : Nat
  cost : Nat
  bound : cross+2+2*cost ≤ direct

def total (zs : List Entry) (f : Entry → Nat) := (zs.map f).sum

theorem sumBound (zs : List Entry) :
    total zs Entry.cross + 2*zs.length + 2*total zs Entry.cost ≤ total zs Entry.direct := by
  induction zs with
  | nil => simp [total]
  | cons a zs ih =>
    have := a.bound
    simp only [total,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem exposed (zs : List Entry) (r spare : Nat)
    (count : 2*r+total zs Entry.direct+spare=12)
    (charges : r+total zs Entry.cost=4) (positive : 1 ≤ zs.length) :
    total zs Entry.cross+spare ≤ 2 := by
  have := sumBound zs
  omega

/-- The obstruction forces both a two-edge upper bound and a
    four-edge lower bound unless all groups are selected. -/
theorem finalCut (zs : List Entry) (r spare h n rank mu nu : Nat)
    (count : 2*r+total zs Entry.direct+spare=12)
    (charges : r+total zs Entry.cost=4) (positive : 1 ≤ zs.length)
    (cut : h ≤ total zs Entry.cross+spare)
    (remaining : 4 ≤ h ∨ n + 2*nu = rank + mu)
    (even : mu % 2 = 0) (excess : n=rank+1) : False := by
  have := exposed zs r spare count charges positive
  omega

theorem twoBound (K l z P r d : Nat)
    (size : 12 ≤ K) (crit : 2 ≤ d) (paid : 2+2*d ≤ P)
    (limit : P ≤ r+2*z) (rare : r ≤ 1)
    (ports : (K-8)*z + 2*P ≤ 2*l) : 3*K ≤ 2*l+12 := by
  have z3 : 3 ≤ z := by omega
  have lower := Nat.mul_le_mul_left (K-8) z3
  omega

theorem shortcut (g l a : Nat)
    (girth : 7 ≤ g) (long : l+4=2*g)
    (shorter : 4*a ≤ l) : 2*a+4 < l := by omega

theorem residual (l n : Nat) (components : 2 ≤ n)
    (cuts : (l+4)*n ≤ 2*l+4) : False := by
  have h := Nat.mul_le_mul_left (l+4) components
  omega

end Boundary.EvenGirth
