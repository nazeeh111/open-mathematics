import Std

/-!
Kernel checks for closing a strip of hexagons.

The combinatorial input to the first check is the matching of exposed ends
after suppressing the untouched paths of a circuit. The six ends have names
a,b,c,A,B,C = 0,1,2,3,4,5. In the four-end case use 0,1,2 for a,b,c
and 3 for the remaining end. These checks do not implement the suppression
of an arbitrary graph, the choice of strip layers, or the geometry.
-/

namespace StripClosing

abbrev Pairing := List (Nat × Nat)

def mate : Pairing → Nat → Nat
  | [], i => i
  | (a,b) :: rest, i =>
    if i == a then b else if i == b then a else mate rest i

def valid (n : Nat) (p : Pairing) : Bool :=
  (List.range n).all fun i =>
    mate p i < n && mate p i != i && mate p (mate p i) == i

/-- Follow p, q, p, q and so on for exactly n steps. -/
def walk : Nat → Nat → Pairing → Pairing → List Nat
  | 0, i, _, _ => [i]
  | t+1, i, p, q => i :: walk t (mate p i) q p

def circuit (n : Nat) (p q : Pairing) : Bool :=
  let xs := walk n 0 p q
  valid n p && valid n q && xs.getLast? == some 0 &&
    (List.range n).all (fun i => xs.contains i)

def splice (p : Pairing) (i : Nat) : Pairing :=
  let j := i+1
  (i,j) :: (mate p i, mate p j) ::
    p.filter (fun e => e.1 != i && e.1 != j && e.2 != i && e.2 != j)

def works (n : Nat) (p q : Pairing) (i j : Nat) : Bool :=
  let u := splice p i
  mate p i != i+1 && valid n u && mate u j != j+1 &&
    circuit n (splice u j) q

def admissibleOrder (n : Nat) (p q : Pairing) : Bool :=
  circuit n p q && (works n p q 0 1 || works n p q 1 0)

def initialSix : Pairing := [(0,3), (1,4), (2,5)]

/-- The outside paths join the three original pairs in a triangle.
One bit at each pair specifies its end directed to the next pair. -/
def outsideSix (u v w : Bool) : Pairing :=
  [(if u then 0 else 3, if v then 4 else 1),
   (if v then 1 else 4, if w then 5 else 2),
   (if w then 2 else 5, if u then 3 else 0)]

theorem sixEnds : ∀ u v w : Bool,
    admissibleOrder 6 initialSix (outsideSix u v w) = true := by decide

def four (i : Fin 3) : Pairing :=
  if i == 0 then [(0,1), (2,3)]
  else if i == 1 then [(0,2), (1,3)]
  else [(0,3), (1,2)]

theorem fourEnds : ∀ i j : Fin 3, i ≠ j →
    admissibleOrder 4 (four i) (four j) = true := by decide

section Postponement

variable {α : Type}

/-- Repeatedly move back by two contacts. -/
def retreat (pred : α → α) : Nat → α → α
  | 0, i => i
  | n+1, i => pred (pred (retreat pred n i))

/-- In the second layer of a simultaneous move, the postponed joins
are a set of nonadjacent starts. Each start is paired to its predecessor.
A closed component would use a nonempty subset of starts and cover all
of their mates. This is impossible if every orbit of two backward steps
contains a gap in the postponed starts. -/
theorem noResidualLoop (pred mate : α → α) (postponed used : α → Prop)
    (nonadjacent : ∀ i, postponed i → ¬ postponed (pred i))
    (ear : ∀ i, postponed i → mate i = pred i)
    (gap : ∀ i, ∃ t, ¬ postponed (retreat pred t i))
    (subset : ∀ i, used i → postponed i)
    (closed : ∀ i, used i → used (mate i) ∨ used (pred (mate i))) :
    ∀ i, ¬ used i := by
  intro i hi
  have all : ∀ t, used (retreat pred t i) := by
    intro t
    induction t with
    | zero => exact hi
    | succ t ih =>
      have step := closed _ ih
      rw [ear _ (subset _ ih)] at step
      cases step with
      | inl h => exact False.elim (nonadjacent _ (subset _ ih) (subset _ h))
      | inr h => exact h
  obtain ⟨t, ht⟩ := gap i
  exact ht (subset _ (all t))

end Postponement

/-- Select edges along a line of reservations. Include the two
exterior boundary values in the returned list. -/
def line : Bool → List Bool → List Bool
  | p, [] => [p]
  | p, x :: xs => p :: line (p != x) xs

def incidences : List Bool → List Bool
  | a :: b :: rest => (a != b) :: incidences (b :: rest)
  | _ => []

theorem line_correct (p : Bool) (xs : List Bool) :
    incidences (line p xs) = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have aux : ∀ q t, incidences (p :: line q t) =
        (p != q) :: incidences (line q t) := by
      intro q t
      cases t <;> rfl
    rw [line, aux, ih]
    cases p <;> cases x <;> rfl

theorem line_endpoint (p : Bool) (xs : List Bool) :
    (line p xs).getLast? = some (xs.foldl (fun a b => a != b) p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have aux : ∀ q t, (p :: line q t).getLast? = (line q t).getLast? := by
      intro q t
      cases t <;> rfl
    rw [line, aux, ih]
    rfl

/-- Even parity gives a choice with no exterior edges. -/
theorem parity_repair (xs : List Bool)
    (even : xs.foldl (fun a b => a != b) false = false) :
    ∃ e, e.head? = some false ∧ e.getLast? = some false ∧ incidences e = xs := by
  refine ⟨line false xs, ?_, ?_, line_correct _ _⟩
  · cases xs <;> rfl
  · rw [line_endpoint, even]

/-- Intermediate positions when each moving contact travels one step
per round until its destination is reached. -/
def position (x y t : Int) : Int := max y (x-t)

theorem preserves_order (x y u v t : Int) (old : x < u) (goal : y < v) :
    position x y t < position u v t := by
  unfold position
  omega

theorem one_place (x y t : Int) :
    position x y (t+1) = position x y t ∨
    position x y (t+1) = position x y t - 1 := by
  unfold position
  omega

/-- Prefix errors are measured in thirds of a contact.
If the two rebalanced colors differ by at most three contacts, the
maximum absolute error on them contracts towards nine thirds. -/
theorem balance (a b c e : Int)
    (sum : a+b+c = 0) (diff : -9 ≤ a-b ∧ a-b ≤ 9)
    (third : -e ≤ c ∧ c ≤ e) :
    -(e+9) ≤ 2*a ∧ 2*a ≤ e+9 ∧ -(e+9) ≤ 2*b ∧ 2*b ≤ e+9 := by
  omega

/-- From a count of retained adjacent pairs to the length bound. -/
theorem loss_bound (h k L blocks : Nat) (retained : Nat → Nat)
    (initial : retained 0 = k)
    (one : ∀ t, t < L → retained t ≤ retained (t+1) + 3*h)
    (last : retained L + blocks ≤ k) :
    blocks ≤ 3*h*L := by
  have accum : ∀ t, t ≤ L → k ≤ retained t + 3*h*t := by
    intro t
    induction t with
    | zero => intro; omega
    | succ t ih =>
      intro ht
      specialize ih (by omega)
      specialize one t (by omega)
      rw [Nat.mul_succ]
      omega
  specialize accum L (by omega)
  omega

#print axioms sixEnds
#print axioms fourEnds
#print axioms noResidualLoop
#print axioms parity_repair
#print axioms preserves_order
#print axioms one_place
#print axioms balance
#print axioms loss_bound

end StripClosing
