import Std

/-!
# Ordinary side certificates by endpoint charges

Each side has two endpoints and two incident triangles. Two distinct spokes
at a site are consecutive exactly when they share a triangle. A charge may
go to either endpoint, except on the rim. At most two charges can go to
one site, and a second needs a consecutive spoke.

An input row (i,j) gives one selection for the entire set of turns. A row
(i,i) uses a single side. Only ordinary sides away from the excluded sites
are eligible. No star moves or orientation cases are needed.

The checker below verifies a finite record of the successful probes. The
geometric charge rule and the preceding checks on the rows are separate
inputs. The results make no assumption about a conflict search heuristic.
-/

namespace ThreeTurnCharges

/-- Sites, sides and triangle labels use the zero-based input numbering. -/
abbrev Site := Nat
abbrev Side := Nat
abbrev Table := List (Side × Side)
abbrev Pool := Side → Bool

/-- Sites x,y are the endpoints. Triangles a,b are the two owners. -/
structure Edge where
  x : Site
  y : Site
  a : Nat
  b : Nat

/-- The catalogue uses the three opening sites as rim and excludes all
old degree-four sites off the opening. -/
structure Board where
  rim : List Site
  excluded : List Site
  sides : List Edge

def Board.edge (B : Board) (i : Side) : Edge :=
  B.sides.getD i ⟨0,0,0,0⟩

def Board.boundary (B : Board) (x : Site) : Bool :=
  B.rim.any (fun z => x == z)

/-- A side of the opening has both endpoints on the triangular rim. -/
def Board.eligible (B : Board) (i : Side) : Bool :=
  let e := B.edge i
  Nat.blt i B.sides.length &&
  !(B.boundary e.x && B.boundary e.y) &&
  !(B.excluded.any (fun z => e.x == z || e.y == z))

def Board.consecutive (B : Board) (i j : Side) : Bool :=
  let e := B.edge i
  let d := B.edge j
  (e.a == d.a || e.a == d.b) || (e.b == d.a || e.b == d.b)

structure Realization where
  free : Side → Bool
  owner : Side → Site

def Available (B : Board) (g : Realization) (i : Side) : Prop :=
  B.eligible i = true ∧ g.free i = true

def Blocked (B : Board) (g : Realization) (i : Side) : Prop :=
  B.eligible i = true ∧ g.free i = false

/-- Geometric hypothesis restricted to blocked eligible sides. -/
structure Lawful (B : Board) (g : Realization) : Prop where
  endpoint : ∀ i, Blocked B g i →
    g.owner i = (B.edge i).x ∨ g.owner i = (B.edge i).y
  interior : ∀ i, Blocked B g i → B.boundary (g.owner i) = false
  neighbors : ∀ i j, Blocked B g i → Blocked B g j →
    i ≠ j → g.owner i = g.owner j → B.consecutive i j = true
  capacity : ∀ i j k, Blocked B g i → Blocked B g j → Blocked B g k →
    i ≠ j → i ≠ k → j ≠ k → g.owner i = g.owner j → g.owner i = g.owner k → False

def Common (B : Board) (g : Realization) (C : Table) : Prop :=
  ∃ row, row ∈ C ∧ Available B g row.1 ∧ Available B g row.2

/-! ## Recording the endpoint search -/

/-- At one site, record the previously assigned side indices. -/
inductive Load where
  | empty
  | one (j : Side)
  | two (j k : Side)

abbrev State := Site → Load

def blank : State := fun _ => .empty

def accepts (B : Board) (s : State) (i : Side) (x : Site) : Bool :=
  !B.boundary x &&
  match s x with
  | .empty => true
  | .one j => B.consecutive i j
  | .two _ _ => false

def push (s : State) (i : Side) (x : Site) : State :=
  fun y =>
    if Nat.beq y x then
      match s x with
      | .empty => .one i
      | .one j => .two i j
      | .two j k => .two j k
    else s y

def remove (U : Pool) (i : Side) : Pool :=
  fun j => if Nat.beq j i then false else U j

/-- A node tries a remaining side and must refute each accepted endpoint.
A missing child is permitted only for a rejected endpoint. -/
inductive Conflict where
  | stop
  | pick (i : Side) (left right : Conflict)

def refutes (B : Board) (U : Pool) (s : State) : Conflict → Bool
  | .stop => false
  | .pick i l r =>
    let e := B.edge i
    let V := remove U i
    (U i && B.eligible i) &&
      ((!accepts B s i e.x || refutes B V (push s i e.x) l) &&
       (!accepts B s i e.y || refutes B V (push s i e.y) r))

private theorem both {p q : Bool} (h : (p && q) = true) :
    p = true ∧ q = true := by
  cases p <;> cases q <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem either {p q : Bool} (h : (p || q) = true) :
    p = true ∨ q = true := by
  cases p <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

private theorem required {p q : Bool} (h : (!p || q) = true) (hp : p = true) :
    q = true := by
  subst p
  exact h

private theorem same_beq (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

variable {B : Board} {g : Realization} {U : Pool} {s : State} {i : Side} {x : Site}

/-- Previously assigned sides are blocked, actually owned at the given
site and absent from the remaining pool. -/
def Recorded (B : Board) (g : Realization) (U : Pool) (x : Site) (i : Side) : Prop :=
  Blocked B g i ∧ g.owner i = x ∧ U i = false

def Fits (B : Board) (g : Realization) (U : Pool) (s : State) : Prop :=
  ∀ x, match s x with
  | .empty => True
  | .one j => Recorded B g U x j
  | .two j k => Recorded B g U x j ∧ Recorded B g U x k ∧ j ≠ k

theorem Recorded.distinct {j : Side} (old : Recorded B g U x j)
    (live : U i = true) : i ≠ j := by
  intro eq
  subst j
  cases old.2.2.symm.trans live

theorem Recorded.remove {j : Side} (old : Recorded B g U x j) (i : Side) :
    Recorded B g (ThreeTurnCharges.remove U i) x j := by
  refine ⟨old.1, old.2.1, ?_⟩
  unfold ThreeTurnCharges.remove
  split
  · rfl
  · exact old.2.2

theorem Fits.accepts_owner (fit : Fits B g U s) (law : Lawful B g)
    (live : U i = true) (blocked : Blocked B g i) (owner : g.owner i = x) :
    accepts B s i x = true := by
  subst x
  unfold accepts
  rw [law.interior i blocked]
  have prev := fit (g.owner i)
  cases load : s (g.owner i) with
  | empty => rfl
  | one j =>
    rw [load] at prev
    exact law.neighbors i j blocked prev.1 (prev.distinct live) prev.2.1.symm
  | two j k =>
    rw [load] at prev
    obtain ⟨hj, hk, diff⟩ := prev
    exact False.elim (law.capacity i j k blocked hj.1 hk.1
      (hj.distinct live) (hk.distinct live) diff hj.2.1.symm hk.2.1.symm)

theorem Fits.push_owner (fit : Fits B g U s) (live : U i = true)
    (blocked : Blocked B g i) (owner : g.owner i = x) :
    Fits B g (remove U i) (push s i x) := by
  have here : Recorded B g (remove U i) x i := by
    refine ⟨blocked, owner, ?_⟩
    unfold remove
    rw [same_beq]
    rfl
  intro y
  have prev := fit y
  unfold push
  by_cases equal : Nat.beq y x = true
  · rw [if_pos equal]
    have same : y = x := Nat.eq_of_beq_eq_true equal
    subst y
    cases h : s x with
    | empty => exact here
    | one j =>
      rw [h] at prev
      exact ⟨here, prev.remove i, prev.distinct live⟩
    | two j k =>
      rw [h] at prev
      exact ⟨prev.1.remove i, prev.2.1.remove i, prev.2.2⟩
  · rw [if_neg equal]
    cases h : s y with
    | empty => exact True.intro
    | one j =>
      rw [h] at prev
      exact prev.remove i
    | two j k =>
      rw [h] at prev
      exact ⟨prev.1.remove i, prev.2.1.remove i, prev.2.2⟩

theorem remove_subset {j : Side} (h : remove U i j = true) : U j = true := by
  unfold remove at h
  split at h
  · cases h
  · exact h

/-- Any ordering of the pending sides is sound. A genuine assignment of
charges must take an accepted branch at each blocked side. -/
theorem refutes_sound (tree : Conflict) (law : Lawful B g)
    (fit : Fits B g U s) (h : refutes B U s tree = true) :
    ∃ j, U j = true ∧ Available B g j := by
  induction tree generalizing U s with
  | stop => cases h
  | pick i l r ihL ihR =>
    change ((U i && B.eligible i) &&
      ((!accepts B s i (B.edge i).x ||
        refutes B (remove U i) (push s i (B.edge i).x) l) &&
       (!accepts B s i (B.edge i).y ||
        refutes B (remove U i) (push s i (B.edge i).y) r))) = true at h
    obtain ⟨head, rest⟩ := both h
    obtain ⟨live, eligible⟩ := both head
    cases free : g.free i with
    | true => exact ⟨i, live, eligible, free⟩
    | false =>
      have blocked : Blocked B g i := ⟨eligible, free⟩
      suffices found : ∃ j, remove U i j = true ∧ Available B g j by
        obtain ⟨j, pending, ok⟩ := found
        exact ⟨j, remove_subset pending, ok⟩
      cases law.endpoint i blocked with
      | inl x =>
        exact ihL (fit.push_owner live blocked x)
          (required (both rest).1 (fit.accepts_owner law live blocked x))
      | inr y =>
        exact ihR (fit.push_owner live blocked y)
          (required (both rest).2 (fit.accepts_owner law live blocked y))

theorem conflict_available (tree : Conflict) (law : Lawful B g)
    (h : refutes B U blank tree = true) : ∃ j, U j = true ∧ Available B g j :=
  refutes_sound tree law (fun _ => True.intro) h

/-- The eligible sides in U have a simultaneous charge assignment. The
complement is declared free so that no constraints are placed on it. -/
def Assignable (B : Board) (U : Pool) : Prop :=
  ∃ owner, Lawful B ⟨fun i => !U i, owner⟩

/-- A verified endpoint search rules out every such assignment. -/
theorem no_assignment (tree : Conflict) (h : refutes B U blank tree = true) :
    ¬ Assignable B U := by
  intro assigned
  obtain ⟨owner, law⟩ := assigned
  obtain ⟨j, live, ok⟩ := conflict_available tree law h
  have contrary : (!U j) = true := ok.2
  rw [live] at contrary
  cases contrary

/-! ## Closure under partner tests -/

def partner : Table → Side → Side → Bool
  | [], _, _ => false
  | (a,b) :: rows, i, j =>
    ((Nat.beq a i && Nat.beq b j) || (Nat.beq a j && Nat.beq b i)) || partner rows i j

def seed (C : Table) : Pool := fun i => partner C i i

def trial (C : Table) (U : Pool) (i : Side) : Pool :=
  fun j => U j || partner C i j

def insert (U : Pool) (i : Side) : Pool :=
  fun j => (Nat.beq i j) || U j

inductive Trace where
  | done (conflict : Conflict)
  | force (i : Side) (trial : Conflict) (next : Trace)

def check (B : Board) (C : Table) (U : Pool) : Trace → Bool
  | .done proof => refutes B U blank proof
  | .force i proof next =>
    (B.eligible i && !U i) &&
    (refutes B (trial C U i) blank proof && check B C (insert U i) next)

variable {C : Table} {j : Side}

theorem partner_sound (hi : Available B g i) (hj : Available B g j)
    (h : partner C i j = true) : Common B g C := by
  induction C with
  | nil => cases h
  | cons p rows ih =>
    obtain ⟨a,b⟩ := p
    cases either h with
    | inl same =>
      cases either same with
      | inl ij =>
        obtain ⟨ai,bj⟩ := both ij
        have ai' : a = i := Nat.eq_of_beq_eq_true ai
        have bj' : b = j := Nat.eq_of_beq_eq_true bj
        subst a b
        exact ⟨(i,j), .head _, hi, hj⟩
      | inr ji =>
        obtain ⟨aj,bi⟩ := both ji
        have aj' : a = j := Nat.eq_of_beq_eq_true aj
        have bi' : b = i := Nat.eq_of_beq_eq_true bi
        subst a b
        exact ⟨(j,i), .head _, hj, hi⟩
    | inr rest =>
      obtain ⟨row, member, left, right⟩ := ih rest
      exact ⟨row, .tail _ member, left, right⟩

/-- If a side already forced into U is found free, a common row exists. -/
def Invariant (B : Board) (g : Realization) (C : Table) (U : Pool) : Prop :=
  ∀ i, U i = true → Available B g i → Common B g C

theorem initial (B : Board) (g : Realization) (C : Table) :
    Invariant B g C (seed C) :=
  fun _ member free => partner_sound free free member

theorem Invariant.force (inv : Invariant B g C U) (law : Lawful B g)
    (i : Side) (tree : Conflict) (trialFails : refutes B (trial C U i) blank tree = true) :
    Invariant B g C (insert U i) := by
  intro k hk free
  cases either hk with
  | inr old => exact inv k old free
  | inl same =>
    have eq : i = k := Nat.eq_of_beq_eq_true same
    subst k
    obtain ⟨j, member, other⟩ := conflict_available tree law trialFails
    cases either member with
    | inl old => exact inv j old other
    | inr pair => exact partner_sound free other pair

theorem check_sound (proof : Trace) (law : Lawful B g)
    (inv : Invariant B g C U) (h : check B C U proof = true) : Common B g C := by
  induction proof generalizing U with
  | done conflict =>
    obtain ⟨i, member, free⟩ := conflict_available conflict law h
    exact inv i member free
  | force i test next ih =>
    obtain ⟨failed, cont⟩ := both (both h).2
    exact ih (inv.force law i test failed) cont

/-- The verified root produces an entire row, independently of the order
in which the search chose sides or the number of previous additions. -/
theorem cover_sound (proof : Trace) (verified : check B C (seed C) proof = true)
    (g : Realization) (law : Lawful B g) :
    ∃ row, row ∈ C ∧ Available B g row.1 ∧ Available B g row.2 :=
  check_sound proof law (initial B g C) verified

/-- One fixed row supplies the whole set of turns when each row has been
validated for them. The turn type can in particular be Fin 3. -/
theorem common_turns (proof : Trace) (verified : check B C (seed C) proof = true)
    (g : Realization) (law : Lawful B g) {Turn : Type}
    (valid : Side × Side → Turn → Prop) (rows : ∀ c, c ∈ C → ∀ t, valid c t) :
    ∃ row, row ∈ C ∧ Available B g row.1 ∧ Available B g row.2 ∧ ∀ t, valid row t := by
  obtain ⟨row, member, ha, hb⟩ := cover_sound proof verified g law
  exact ⟨row, member, ha, hb, rows row member⟩

#print axioms Fits.accepts_owner
#print axioms Fits.push_owner
#print axioms refutes_sound
#print axioms conflict_available
#print axioms no_assignment
#print axioms partner_sound
#print axioms initial
#print axioms Invariant.force
#print axioms check_sound
#print axioms cover_sound
#print axioms common_turns

end ThreeTurnCharges
