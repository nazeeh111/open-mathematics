import Std

/-!
# The two odd ladders in the convex case

Number columns in passage order, starting at zero. The first ladder
has 2m+1 columns. In these columns false means P and true means Y.
Column 2m+1 consists of the two joining cells U (true) and V (false).
The last 2n+1 columns run backwards through the second ladder. In
these columns false means Z and true means Q. The graph permits both
horizontal links except at the two interfaces with the joining cells.

The proof establishes the Hamiltonian path in this graph for arbitrary
lengths. The identification of graph nodes with positive tetrahedra
and the geometric realization of each used edge are in the article.
-/

namespace AdjacentLadders

abbrev Cell := Nat × Bool

def forward (m : Nat) (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
  (b.1 = a.1 + 1 ∧ a.2 = b.2 ∧
   (a.1 = 2*m → a.2 = true) ∧ (a.1 = 2*m+1 → a.2 = false))

def walk (m : Nat) : List Cell → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => forward m a b ∧ walk m (b :: xs)

def order : Nat → Nat → List Cell
  | i, 0 => [(i, false), (i, true)]
  | i, k+1 => (i, false) :: (i, true) :: (i+1, true) ::
      (i+1, false) :: order (i+2) k

theorem order_mem (i k : Nat) (c : Cell) :
    c ∈ order i k ↔ i ≤ c.1 ∧ c.1 ≤ i+2*k := by
  induction k generalizing i with
  | zero =>
    rcases c with ⟨j, side⟩
    cases side <;> simp [order] <;> omega
  | succ k ih =>
    rcases c with ⟨j, side⟩
    cases side <;> simp [order, ih] <;> omega

theorem order_nodup (i k : Nat) : (order i k).Nodup := by
  induction k generalizing i with
  | zero => simp [order]
  | succ k ih =>
    simp [order, List.nodup_cons, order_mem, ih] <;> omega

theorem order_front (i k : Nat) :
    ∃ tail, order i k = (i, false) :: tail := by
  cases k <;> simp [order]

theorem order_last (i k : Nat) :
    (order i k).getLast? = some (i+2*k, true) := by
  induction k generalizing i with
  | zero => simp [order]
  | succ k ih =>
    simp [order, List.getLast?_cons, ih] <;> omega

theorem order_walk (m i k : Nat) (hi : i % 2 = 0) :
    walk m (order i k) := by
  induction k generalizing i with
  | zero => simp [order, walk, forward]
  | succ k ih =>
    have h := ih (i+2) (by omega)
    obtain ⟨tail, htail⟩ := order_front (i+2) k
    rw [htail] at h
    rw [order, htail]
    simp [walk, forward, h] <;> omega

def Hamiltonian (m n : Nat) (l : List Cell) : Prop :=
  walk m l ∧ l.Nodup ∧
  (∀ c : Cell, c ∈ l ↔ c.1 ≤ 2*m + 2*n + 2) ∧
  l.head? = some (0,false) ∧
  l.getLast? = some (2*m + 2*n + 2,true)

theorem two_odd_ladders (m n : Nat) :
    Hamiltonian m n (order 0 (m+n+1)) := by
  refine ⟨order_walk _ _ _ rfl, order_nodup _ _, ?_, ?_, ?_⟩
  · intro c
    rw [order_mem]
    omega
  · simp [order]
  · rw [order_last]
    congr 2 <;> omega

#print axioms two_odd_ladders

end AdjacentLadders
