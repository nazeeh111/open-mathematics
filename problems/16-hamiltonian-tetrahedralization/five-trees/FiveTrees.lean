import Std

/-!
# Local checks for Five tree deletions and prescribed paths in a pentagonal disk

The statements below concern the corner arithmetic, equality of edge budgets,
degree counts and a four-sector obstruction.  The embedding arguments are
proved in the article.
-/

namespace FiveTrees

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Label := Fin 5
abbrev Row := Label × Label × Label

def jump (a b : Label) : Nat := (b.val + 5 - a.val) % 5

/-- A forward step from a to b contains the unit step j to j+1. -/
def crosses (j a b : Label) : Bool := decide (jump a j < jump a b)

/-- Positive side jumps of sum five give types (1,2,2) and (1,1,3). -/
def triangular (a b c : Label) : Bool :=
  decide (0 < jump a b ∧ 0 < jump b c ∧ 0 < jump c a ∧
    jump a b + jump b c + jump c a = 5)

/-- Clockwise triples with the owner first. -/
def rows : List Row := [
  (2,4,1), (2,0,1), (2,3,1),
  (3,0,1), (3,0,2), (3,4,1), (3,4,2),
  (4,0,2), (4,0,3), (4,0,1)]

theorem owner_table : ∀ a b c : Label,
    (triangular a b c && crosses 0 b c) = true ↔ (a,b,c) ∈ rows := by
  decide +kernel

/-- A side out of an owner crossing threshold two starts at label two.
The spoke on the other side of that corner is short. -/
theorem crossing_at_owner : ∀ a b c : Label,
    (a,b,c) ∈ rows → crosses 2 a b = true →
    a = 2 ∧ c = 1 ∧ jump c a = 1 := by
  decide +kernel

/-- Only one oriented side with positive jump at most three can
simultaneously cross thresholds zero and two. -/
theorem double_crossing : ∀ a b : Label, jump a b ≤ 3 →
    crosses 0 a b = true → crosses 2 a b = true → a = 0 ∧ b = 3 := by
  decide +kernel

/-- On the other side of that exceptional side the opposite triangle is
ordinary and directed back from the corner labeled three. -/
theorem opposite_owner : ∀ c : Label,
    triangular 3 0 c = true → (3,0,c) ∈ rows := by
  decide +kernel

/-- The only excess over one mark per ordinary side uses both slots of
the sole ordinary side. -/
theorem slot_excess (h s marks : Nat) (available : h + s ≤ 3)
    (count : marks + 1 = h + s) (slots : marks ≤ 2*h) :
    h < marks ↔ h = 1 ∧ s = 2 ∧ marks = 2 := by
  omega

theorem edge_budget (n : Nat) :
    5 * (3*n+2) + 5 = 5 * (2*n+3) + 5*n := by
  omega

theorem sum_le (L : List (Nat × Nat))
    (h : ∀ e ∈ L, e.1 ≤ e.2) :
    (L.map Prod.fst).sum ≤ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add (h a (by simp))
    exact ih (fun x hx => h x (by simp [hx]))

/-- Equality of the total forces equality at every edge, with no bound
on the number of edges. -/
theorem each_budget (L : List (Nat × Nat))
    (h : ∀ e ∈ L, e.1 ≤ e.2)
    (total : (L.map Prod.fst).sum = (L.map Prod.snd).sum) :
    ∀ e ∈ L, e.1 = e.2 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have first := h a (by simp)
    have rest : ∀ e ∈ t, e.1 ≤ e.2 := fun x hx => h x (by simp [hx])
    have bound := sum_le t rest
    simp only [List.map_cons, List.sum_cons] at total
    intro e he
    rcases List.mem_cons.mp he with eq | mem
    · subst e
      omega
    · exact ih rest (by omega) e mem

/-- No nonempty set of surviving inner vertices satisfies both sparsity
bounds, minimum surviving degree four and the spoke restriction. -/
theorem no_terminal_graph (h a b : Nat) (nonempty : h ≥ 1)
    (degree : 4*h ≤ 2*a + b) (outer : a+b+5+3 ≤ 2*(h+5))
    (inner : h ≥ 2 → a+3 ≤ 2*h)
    (singleton : h = 1 → a = 0 ∧ b ≤ 3) : False := by
  omega

/-- Two unmarked sectors must each use both bordering spokes.
The intervening marked sector would then have even degree. -/
theorem opposite_sectors (a b c d : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1)
    (one : 0 < a+b ∧ (a+b)%2 = 0) (two : 0 < c+d ∧ (c+d)%2 = 0)
    (marked : (b+c)%2 = 1) : False := by
  omega

#print axioms owner_table
#print axioms crossing_at_owner
#print axioms double_crossing
#print axioms opposite_owner
#print axioms slot_excess
#print axioms edge_budget
#print axioms sum_le
#print axioms each_budget
#print axioms no_terminal_graph
#print axioms opposite_sectors

end FiveTrees
