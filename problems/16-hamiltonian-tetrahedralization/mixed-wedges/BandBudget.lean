import Std

/-!
Cell costs of the mixed-wedge construction. These generic arithmetic
relations do not assert a geometrical realization. A window side with l
rim edges and r interior red sites has l+2*r old cells and the return
is charged at most twice its number of labels beyond the four endpoints.
Every nonempty private band used in a change is counted once.
-/
namespace BandBudget

inductive Wedge : Nat → Nat → Prop where
  | direct (d) : Wedge d (2*d)
  | child {d s} : Wedge d s → Wedge (d+1) (s+1)
  | extension {d s} : Wedge d s → (e t : Nat) → t ≤ 2*e →
      Wedge (d+e) (s+t)
  | shorten {d s} : Wedge d s → (j : Nat) → Wedge (d+j) (s+2*j)

theorem wedgeBound {d s} (h : Wedge d s) : s ≤ 2*d := by
  induction h <;> omega

theorem strictBand (m l r s : Nat) (h : Wedge (l-1+r) s)
    (pos : 1 ≤ l) :
    m+2+s ≤ m+2*r+l+l := by
  have b := wedgeBound h
  omega

/-- Parameters count old cells, new cells, sides, and the sum of
    l-1 over the private bands actually used by an operation. -/
inductive Edit : Nat → Nat → Nat → Nat → Prop where
  | zero (m : Nat) : Edit m m m 0
  | layer (m : Nat) (n : Nat) (h : 3 ≤ m) (t : n ≤ 2*m-3) :
      Edit (m-1) n m 0
  | strict (m l r s : Nat) (min : 3 ≤ m) (pos : 1 ≤ l)
      (h : Wedge (l-1+r) s) : Edit (m+2*r+l) (m+2+s) m (l-1)
  | single (m l r s : Nat) (min : 3 ≤ m) (pos : 1 ≤ l)
      (h : Wedge (l-1+r) s) : Edit (m+2*r+l) (2*m-2+s) m (l-1)
  | both (m l r s k t u : Nat) (min : 5 ≤ m) (p : 1 ≤ l)
      (q : 1 ≤ k) (h : Wedge (l-1+r) s) (h' : Wedge (k-1+t) u) :
      Edit (m+1+2*r+l+2*t+k) (2*m-1+s+u) m ((l-1)+(k-1))
  | ears {a b c d u v} : Edit a b 3 u → Edit c d 3 v →
      Edit (a+c) (b+d) 4 (u+v)
  | save {a b b' m u} : Edit a b m u → b' ≤ b → Edit a b' m u

theorem editBound {a b m u} (op : Edit a b m u) (min : 3 ≤ m) :
    b+2 ≤ a+m+u := by
  induction op with
  | zero _ | layer _ _ _ _ => omega
  | strict _ _ _ _ _ _ h | single _ _ _ _ _ _ h =>
      have := wedgeBound h
      omega
  | both _ _ _ _ _ _ _ _ _ _ h h' =>
      have := wedgeBound h
      have := wedgeBound h'
      omega
  | ears _ _ ha hb =>
      have := ha (by decide)
      have := hb (by decide)
      omega
  | save _ _ h =>
      have := h min
      omega

/-- a,b are the cumulative old and new cell counts, k the number
    of processed faces, g the number of private rim edges, and e
    the total number of incidences with the remaining cyclic blocks. -/
inductive Account : Nat → Nat → Nat → Nat → Nat → Prop where
  | base (i) : Account i i 0 0 0
  | inactive {a b k r e} : Account a b k r e →
      (l t : Nat) → 2 ≤ l+t → Account a b (k+1) (r+l) (e+t)
  | active {a b k r e i j m u} : Account a b k r e →
      Edit i j m u → 3 ≤ m →
      (l t : Nat) → m+u ≤ l+t →
      Account (a+i) (b+j) (k+1) (r+l) (e+t)

theorem accounts {a b k r e} (h : Account a b k r e) :
    b + 2*k ≤ a + r + e := by
  induction h with
  | base _ => omega
  | inactive _ _ _ _ _ => omega
  | active _ op min _ _ _ _ =>
      have := editBound op min
      omega

/-- In a tree on k polygon nodes and j other nodes the degree sum
    is 2(k+j-1). Every other retained node has degree at least two. -/
theorem cycleCount {a b k r e R G n j D : Nat}
    (h : Account a b k r e)
    (tree : e + D + 2 = 2*(k+j)) (leaves : 2*j ≤ D)
    (cone : a + 2 = 2*R + G) (disjoint : r ≤ G)
    (order : n = R+G+1) : b+6 ≤ 2*n := by
  have := accounts h
  omega

end BandBudget

#print axioms BandBudget.wedgeBound
#print axioms BandBudget.editBound
#print axioms BandBudget.accounts
#print axioms BandBudget.cycleCount
