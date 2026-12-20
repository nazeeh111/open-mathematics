import Std
/- All margins below are scaled by sixteen unless specified.
   The parameters twiceM, twiceN, twiceE use units of one half. -/
namespace Boundary.Charge

theorem codes (s r d k c p q : Nat)
    (internal : k + d = s + c)
    (first : p + k = r + c) (second : q + k + r = 2*s + c) :
    p + s = d + r ∧ p + q = 2*d := by omega

theorem localCount (p q d a b t c o e hits missing : Nat)
    (dual : p + q = 2*d)
    (closed : c + a + hits = p)
    (opened : o + (t-missing) = q + b - a)
    (contained : a ≤ b)
    (shorter : missing ≤ t) (rank : e + missing = hits) :
    c + o + 2*a + t + e = 2*d + b := by omega

theorem outsideLoss (d a l : Nat) (actual : 3 ≤ d+a) (visit : a ≤ l) :
    4 ≤ 2*d+l ∨ (d=0 ∧ a=3 ∧ l=3) := by omega

theorem directTarget (visits : Nat) :
    3 + visits + 2 - 4 = 1 + visits ∧ 1 ≤ 1 + visits := by omega

theorem inside (d l a marker : Nat)
    (bound : 3 ≤ d+a) (used : a ≤ l)
    (markerOn : d=2 → l=1 → marker=1)
    (small : d ≤ 1 → 2*a ≤ l) :
    6 ≤ 2*d+l+marker := by omega

theorem disconnected (d a l x y : Nat) (pieces : 2 ≤ x+y)
    (bound : 2*x+3*y ≤ d+a) (used : a ≤ l)
    (size : d ≤ 1 → y=0 → 5 ≤ x)
    (single : x=1 → y=1 → d=0 → a=l → a ≤ 4) :
    6 ≤ 2*d+l := by omega

theorem exposure (k t d l c marker : Nat)
    (cost : t ≤ k) (count : 2*d+l ≤ k+c)
    (margin : 6 ≤ 2*d+l+marker) :
    4-k ≤ if c=0 then marker else min (4-t) (c+marker-2) := by
  split <;> omega

structure Large where
  twiceM : Nat
  ends : Nat
  free : Nat
  raised : 2 ≤ twiceM
  count : ends ≤ twiceM + 4
  subset : free ≤ ends

def reserve (a : Large) := 8*a.twiceM - a.free
def cap (x : Nat) := min 16 (4*x)

theorem one (a : Large) :
    10 ≤ reserve a ∧ (3 ≤ a.twiceM → 16 ≤ reserve a) ∧
    (a.free ≤ 4 → 12 ≤ reserve a) ∧ (a.free=0 → 16 ≤ reserve a) ∧
    reserve a+a.free=8*a.twiceM := by
  have := a.raised
  have := a.count
  have := a.subset
  unfold reserve
  omega

structure Group where
  parts : List Large
  x : Nat
  y : Nat
  allTargets : parts = [] → 4 ≤ x+y
  noTarget : ∀ a, parts = [a] → a.twiceM=2 → x+y=0 → a.free=0
  oneTarget : ∀ a, parts = [a] → a.twiceM=2 → x+y=1 → a.free ≤ 4

theorem payGroup (g : Group) :
    16 ≤ (g.parts.map reserve).sum + 5*g.y + cap g.x := by
  unfold cap
  cases e : g.parts with
  | nil =>
    have := g.allTargets e
    simp only [List.map_nil, List.sum_nil]
    omega
  | cons a t =>
    have ha := one a
    have := a.raised
    cases t with
    | nil =>
      have h0 := g.noTarget a e
      have h1 := g.oneTarget a e
      simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      omega
    | cons b t =>
      have hb := one b
      simp only [List.map_cons,List.sum_cons]
      omega

theorem allGroups (gs : List Group) :
    16 * gs.length ≤ (gs.map (fun g => (g.parts.map reserve).sum)).sum +
      5*(gs.map Group.y).sum + (gs.map (fun g => cap g.x)).sum := by
  induction gs with
  | nil => simp
  | cons a t ih =>
    have := payGroup a
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem gram (odd two twiceE rank : Nat)
    (diag : odd ≤ rank) (pair : 0 < two → 2 ≤ rank)
    (upper : rank ≤ twiceE) : cap (odd+two) ≤ 8*twiceE := by
  unfold cap
  omega

theorem allowOthers (x y : Nat) : cap (x+y) ≤ cap x + 4*y := by
  unfold cap
  omega

theorem columns (q cols rows loss : Nat)
    (degree : q ≤ 4*cols) (width : cols ≤ 4*rows) (rank : rows ≤ loss) :
    q ≤ 16*loss := by omega

theorem outside (ends twiceN : Nat) (cases :
    (6 ≤ ends ∧ ends ≤ twiceN+4) ∨ (3 ≤ ends ∧ ends ≤ twiceN+2)) :
    ends ≤ 8*twiceN := by omega

theorem visited (targets visits : Nat) (bound : targets ≤ 2*visits) :
    4*targets ≤ 8*visits := by omega

theorem pairs (targets closed : Nat) (bound : targets ≤ 2*closed) :
    4*targets ≤ 8*closed := by omega

theorem centres (r v e : Nat) (pos : 1 ≤ r)
    (degree : 2*e ≤ 4*v)
    (count : v ≤ 5+3*(r-1)) (few : r=1 → e ≤ 6) :
    2*e ≤ 16*r := by omega

/-- A is the sum of the doubled raised charges for nonsingletons,
    B the doubled charges at targets with ports. H counts trail credits
    and component increases in half units. -/
theorem budget (d m A B y capSum free N R E w H score : Nat)
    (paid : 16*m+free ≤ 8*A + 5*y + capSum)
    (targets : capSum ≤ 16*R + 8*E + 8*N + 8*w + free + 3*y)
    (ports : y ≤ B)
    (account : 2*d+2 + A+B+N + 2*R + E+w ≤ H + 2*m)
    (disjoint : H ≤ score) (critical : 1 ≤ d) :
    2*d+2 ≤ H ∧ 4 ≤ score := by omega

end Boundary.Charge
