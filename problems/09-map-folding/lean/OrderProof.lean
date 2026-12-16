import Std

/-!
Finite statements in the layer-order model. A test is a finite list of
directed page edges, some further comparisons and some orders to exclude.
Excluding a word means that at least one of its consecutive comparisons
must fail. The proof terms in OrderTactic use only the rules below.
-/

namespace ThreeRows

abbrev Pair := Nat × Nat
abbrev Rank := Nat → Nat

structure Arrow where
  a : Nat
  b : Nat
  page : Nat
  deriving Repr, DecidableEq, Inhabited

structure Test where
  size : Nat
  edges : Array Arrow
  given : Array Pair
  broken : Array (List Pair)
  deriving Repr, DecidableEq

def Less (r : Rank) (a b : Nat) : Prop := r a < r b

/-- Curried form of the assertion that not all pairs are increasing. -/
def Fails (r : Rank) : List Pair → Prop
  | [] => False
  | (a, b) :: tail => Less r a b → Fails r tail

theorem fails_iff (r : Rank) (s : List Pair) :
    Fails r s ↔ ¬ ∀ p ∈ s, r p.1 < r p.2 := by
  induction s with
  | nil => simp [Fails]
  | cons p s ih =>
    rcases p with ⟨a,b⟩
    simp [Fails, Less, ih, not_and]

def Separated (r : Rank) (e f : Arrow) : Prop :=
  ¬ (r e.a < r f.a ∧ r f.a < r e.b ∧ r e.b < r f.b)

structure Realizes (q : Test) (r : Rank) : Prop where
  distinct : ∀ i j, i < q.size → j < q.size → i ≠ j → r i ≠ r j
  arrows : ∀ e ∈ q.edges, r e.a < r e.b
  page : ∀ e ∈ q.edges, ∀ f ∈ q.edges, e.page = f.page → Separated r e f
  extra : ∀ p ∈ q.given, r p.1 < r p.2
  missing : ∀ ps ∈ q.broken, Fails r ps

def Impossible (q : Test) : Prop := ∀ r : Rank, Realizes q r → False

namespace Rules

theorem cycle (r : Rank) (a b c : Nat) :
    Less r b a → Less r c b → Less r a c → False := by
  unfold Less
  omega

theorem force (q : Test) (r : Rank) (m : Realizes q r) (a b : Nat)
    (ok : decide (a < q.size ∧ b < q.size ∧ a ≠ b) = true) :
    (Less r b a → False) → Less r a b := by
  obtain ⟨ha,hb,ne⟩ := of_decide_eq_true ok
  have := m.distinct a b ha hb ne
  unfold Less
  exact fun h => Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) this

theorem arrow (q : Test) (r : Rank) (m : Realizes q r) (i : Nat)
    (ok : decide (i < q.edges.size) = true) :
    let e := q.edges[i]'(of_decide_eq_true ok)
    Less r e.b e.a → False := by
  have := m.arrows _ (Array.getElem_mem (of_decide_eq_true ok))
  exact Nat.not_lt_of_ge (Nat.le_of_lt this)

theorem given (q : Test) (r : Rank) (m : Realizes q r) (i : Nat)
    (ok : decide (i < q.given.size) = true) :
    let p := q.given[i]'(of_decide_eq_true ok)
    Less r p.2 p.1 → False := by
  have := m.extra _ (Array.getElem_mem (of_decide_eq_true ok))
  exact Nat.not_lt_of_ge (Nat.le_of_lt this)

theorem broken (q : Test) (r : Rank) (m : Realizes q r) (i : Nat)
    (ok : decide (i < q.broken.size) = true) :
    Fails r (q.broken[i]'(of_decide_eq_true ok)) :=
  m.missing _ (Array.getElem_mem (of_decide_eq_true ok))

theorem cross (q : Test) (r : Rank) (m : Realizes q r) (i j : Nat)
    (hi : decide (i < q.edges.size) = true)
    (hj : decide (j < q.edges.size) = true)
    (hp : decide ((q.edges[i]'(of_decide_eq_true hi)).page =
                  (q.edges[j]'(of_decide_eq_true hj)).page) = true) :
    let e := q.edges[i]'(of_decide_eq_true hi)
    let f := q.edges[j]'(of_decide_eq_true hj)
    Less r e.a f.a → Less r f.a e.b → Less r e.b f.b → False :=
  fun x y z => m.page _ (Array.getElem_mem (of_decide_eq_true hi))
    _ (Array.getElem_mem (of_decide_eq_true hj)) (of_decide_eq_true hp) ⟨x,y,z⟩

end Rules
end ThreeRows
