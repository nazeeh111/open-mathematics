import Std

namespace PolygonOwners

/-- A list of regions, with the number of incident exterior arcs and the
number of rim terminals charged to each. -/
structure Region where
  degree : Nat
  owners : Nat

theorem sum_local_bounds (rs : List Region)
    (h : ∀ r ∈ rs, r.owners + 2 ≤ 2 * r.degree) :
    (rs.map Region.owners).sum + 2 * rs.length ≤ 2 * (rs.map Region.degree).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have head := h r (by simp)
    have tail := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The boundary-region count, arc incidences and ownership partition cannot
all hold when every region loses two potential charges. -/
theorem owner_contradiction (k : Nat) (rs : List Region)
    (regions : rs.length = k + 1)
    (incidences : (rs.map Region.degree).sum = 2 * k)
    (owners : (rs.map Region.owners).sum = 2 * k)
    (losses : ∀ r ∈ rs, r.owners + 2 ≤ 2 * r.degree) : False := by
  have bound := sum_local_bounds rs losses
  omega

/-- Adjoining two new rim terminals without changing the type of old labels. -/
inductive Ear (V : Type) where
  | old (x : V)
  | first
  | second
  deriving DecidableEq

/-- Connectedness in the union of two undirected pairings. -/
inductive Joined (a b : V → V) : V → V → Prop where
  | refl (x) : Joined a b x x
  | left (x) : Joined a b x (a x)
  | right (x) : Joined a b x (b x)
  | symm : Joined a b x y → Joined a b y x
  | trans : Joined a b x y → Joined a b y z → Joined a b x z

/-- Pair the two new consecutive terminals in the original matching. -/
def extend (a : V → V) : Ear V → Ear V
  | .old x => .old (a x)
  | .first => .second
  | .second => .first

/-- Insert the two terminals immediately after g in the cyclic successor. -/
def insertAfter [DecidableEq V] (succ : V → V) (g : V) : Ear V → Ear V
  | .old x => if x = g then .first else .old (succ x)
  | .first => .second
  | .second => .old (succ g)

/-- In the second matching replace the pair (t,b t) by (second,t)
and (first,b t). -/
def splice [DecidableEq V] (b : V → V) (t : V) : Ear V → Ear V
  | .old x => if x = t then .second else if x = b t then .first else .old (b x)
  | .first => .old (b t)
  | .second => .old t

theorem extend_pairing (a : V → V) (inv : ∀ x, a (a x) = x) (free : ∀ x, a x ≠ x) :
    (∀ x, extend a (extend a x) = x) ∧ (∀ x, extend a x ≠ x) := by
  constructor <;> intro x <;> cases x <;> simp [extend, inv, free]

theorem splice_pairing [DecidableEq V] (b : V → V) (t : V)
    (inv : ∀ x, b (b x) = x) (free : ∀ x, b x ≠ x) :
    (∀ x, splice b t (splice b t x) = x) ∧ (∀ x, splice b t x ≠ x) := by
  constructor <;> intro x <;> cases x with
  | first => simp [splice, free]
  | second => simp [splice]
  | old x =>
    by_cases h : x = t
    · subst x; simp [splice]
    · by_cases q : x = b t
      · subst x; simp [splice, free]
      · have h' : b x ≠ t := fun eq => q (by rw [← eq, inv])
        have q' : b x ≠ b t := fun eq => h (by simpa [inv] using congrArg b eq)
        simp [splice, h, q, h', q', inv, free]

/-- Conjugating the original matching by one cyclic step still gives exactly
the constructed complementary matching after insertion. -/
theorem rotation_splice [DecidableEq V] (a b succ : V → V) (g : V)
    (inj : ∀ {x y}, succ x = succ y → x = y)
    (ainv : ∀ x, a (a x) = x) (afree : ∀ x, a x ≠ x)
    (rot : ∀ x, b (succ x) = succ (a x)) :
    ∀ x, splice b (succ g) (insertAfter succ g x) =
      insertAfter succ g (extend a x) := by
  intro x
  cases x with
  | first => simp [extend, insertAfter, splice]
  | second => simp [extend, insertAfter, splice]
  | old x =>
    by_cases h : x = g
    · subst x; simp [extend, insertAfter, splice, afree, rot]
    · have hs : succ x ≠ succ g := fun eq => h (inj eq)
      by_cases q : x = a g
      · subst x; simp [extend, insertAfter, splice, afree, ainv, rot, hs]
      · have qs : succ x ≠ succ (a g) := fun eq => q (inj eq)
        have aq : a x ≠ g := fun eq => q (by rw [← eq, ainv])
        simp [extend, insertAfter, splice, hs, qs, h, aq, rot]

/-- Replacing the old second-matching edge t--b(t) by the alternating
three-edge path t--second--first--b(t) preserves a single component. -/
theorem splice_connected [DecidableEq V] (a b : V → V) (t : V)
    (inv : ∀ x, b (b x) = x)
    (connected : ∀ x y, Joined a b x y) :
    ∀ x y, Joined (extend a) (splice b t) x y := by
  let R := Joined (extend a) (splice b t)
  have detour : R (.old t) (.old (b t)) := by
    exact (Joined.symm (Joined.right (a := extend a) (b := splice b t) .second)).trans
      ((Joined.left (a := extend a) (b := splice b t) .second).trans
        (Joined.right (a := extend a) (b := splice b t) .first))
  have lift {x y} (path : Joined a b x y) : R (.old x) (.old y) := by
    induction path with
    | refl => exact .refl _
    | left => exact .left _
    | right x =>
      by_cases h : x = t
      · subst x; exact detour
      · by_cases q : x = b t
        · subst x; rw [inv]; exact detour.symm
        · simpa [R, splice, h, q] using
            (Joined.right (a := extend a) (b := splice b t) (.old x))
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  have toRoot (x : Ear V) : R x (.old t) := by
    cases x with
    | old x => exact lift (connected x t)
    | first => exact (Joined.right (a := extend a) (b := splice b t) .first).trans detour.symm
    | second => exact Joined.right (a := extend a) (b := splice b t) .second
  intro x y
  exact (toRoot x).trans (toRoot y).symm

theorem inserted_injective [DecidableEq V] (succ : V → V) (g : V)
    (inj : ∀ {x y}, succ x = succ y → x = y) :
    ∀ {x y}, insertAfter succ g x = insertAfter succ g y → x = y := by
  intro x y eq
  have sEq (u v : V) : succ u = succ v ↔ u = v := ⟨fun h => inj h, fun h => congrArg succ h⟩
  cases x <;> cases y <;> simp only [insertAfter] at eq
  all_goals repeat' split at eq
  all_goals simp_all [sEq]

/-- Recursive combinatorial presentation of a noncrossing matching: begin with
two terminals and insert an adjacent matched pair at any boundary gap. -/
inductive EarDiagram : Type → Type 1 where
  | base : EarDiagram Bool
  | add : EarDiagram V → V → EarDiagram (Ear V)

def EarDiagram.decEq : (d : EarDiagram V) → DecidableEq V
  | .base => inferInstance
  | .add d _ => letI := d.decEq; inferInstance

def EarDiagram.mate : EarDiagram V → V → V
  | .base => Bool.not
  | .add d _ => extend d.mate

def EarDiagram.next : EarDiagram V → V → V
  | .base => Bool.not
  | .add d g => @insertAfter _ d.decEq d.next g

def EarDiagram.partner : EarDiagram V → V → V
  | .base => Bool.not
  | .add d g => @splice _ d.decEq d.partner (d.next g)

structure SingleCircuit (a b succ : V → V) : Prop where
  firstInv : ∀ x, a (a x) = x
  firstFree : ∀ x, a x ≠ x
  secondInv : ∀ x, b (b x) = x
  secondFree : ∀ x, b x ≠ x
  succInj : ∀ {x y}, succ x = succ y → x = y
  rotation : ∀ x, b (succ x) = succ (a x)
  connected : ∀ x y, Joined a b x y

/-- For every recursively presented diagram, rotating its matching by one
terminal gives a second perfect matching whose union with the first is one
alternating circuit (including the doubled edge on two terminals). -/
theorem ear_circuit (d : EarDiagram V) : SingleCircuit d.mate d.partner d.next := by
  induction d with
  | base =>
    constructor
    · intro x; cases x <;> decide
    · intro x; cases x <;> decide
    · intro x; cases x <;> decide
    · intro x; cases x <;> decide
    · intro x y eq; cases x <;> cases y <;> simp_all [EarDiagram.next]
    · intro x; cases x <;> rfl
    · intro x y; cases x <;> cases y <;> first | exact .refl _ | exact .left _
  | add d g ih =>
    letI := d.decEq
    obtain ⟨ai, af⟩ := extend_pairing _ ih.firstInv ih.firstFree
    obtain ⟨bi, bf⟩ := splice_pairing _ (d.next g) ih.secondInv ih.secondFree
    exact ⟨ai, af, bi, bf, inserted_injective _ g (fun h => ih.succInj h),
      rotation_splice _ _ _ g (fun h => ih.succInj h) ih.firstInv ih.firstFree ih.rotation,
      splice_connected _ _ _ ih.secondInv ih.connected⟩

#print axioms ear_circuit
#print axioms owner_contradiction
#print axioms extend_pairing
#print axioms splice_pairing
#print axioms rotation_splice
#print axioms splice_connected

end PolygonOwners
