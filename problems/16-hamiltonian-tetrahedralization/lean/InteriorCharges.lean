import Std

/-!
# Implication certificates for ordinary side selections

For side i the literals 2i and 2i+1 choose its two endpoints. A charge
cannot land on the rim. Charges of different sides at the same site
must come from consecutive spokes, witnessed by a shared triangle.
These facts give directed implications. Contradictory paths disprove
an assignment without any completeness assumption on the path search.

The second rule checks an exceptional set of sides against the numerical
and incidence hypotheses of the geometric density lemma. Only boards
with a listed exceptional set need the extra geometric input.
-/

namespace InteriorCharges

abbrev Pool := Nat → Bool

/-- Little-endian storage. Site and triangle labels occupy one byte.
A membership mask has one bit per label. -/
def byte (n i : Nat) := (n >>> (8*i)) % 256

def bit (n i : Nat) := Nat.beq ((n >>> i) % 2) 1

structure Group where
  sites : List Nat
  sides : List Nat

/-- For side i, byte positions 2i and 2i+1 give its two endpoints,
its incident triangles, or its opposite sites. Only a board with
density tests uses the opposite sites and the fixed-side mask. -/
structure Board where
  n : Nat
  ends : Nat
  faces : Nat
  rim : Nat
  avoid : Nat
  poles : Nat := 0
  fixed : Nat := 0
  groups : List Group := []

def Board.atEnd (B : Board) (i : Nat) (b : Bool) : Nat :=
  byte B.ends (2*i + if b then 1 else 0)

def Board.eligible (B : Board) (i : Nat) : Bool :=
  let x := B.atEnd i false
  let y := B.atEnd i true
  Nat.blt i B.n && !(bit B.rim x && bit B.rim y) &&
    !(bit B.avoid x || bit B.avoid y)

def Board.consecutive (B : Board) (i j : Nat) : Bool :=
  let a := byte B.faces (2*i)
  let b := byte B.faces (2*i+1)
  let c := byte B.faces (2*j)
  let d := byte B.faces (2*j+1)
  (Nat.beq a c || Nat.beq a d) || (Nat.beq b c || Nat.beq b d)

structure Realization where
  free : Nat → Bool
  owner : Nat → Bool

def Available (B : Board) (g : Realization) (i : Nat) : Prop :=
  B.eligible i = true ∧ g.free i = true

def Blocked (B : Board) (g : Realization) (i : Nat) : Prop :=
  B.eligible i = true ∧ g.free i = false

/-- Geometric hypotheses on blocked eligible sides. The owner bit chooses
the endpoint charged by the side. -/
structure Angles (B : Board) (g : Realization) : Prop where
  interior : ∀ i, Blocked B g i → bit B.rim (B.atEnd i (g.owner i)) = false
  adjacent : ∀ i j, Blocked B g i → Blocked B g j → i ≠ j →
    B.atEnd i (g.owner i) = B.atEnd j (g.owner j) → B.consecutive i j = true

private theorem both {p q : Bool} (h : (p && q) = true) :
    p = true ∧ q = true := by
  cases p <;> cases q <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem either {p q : Bool} (h : (p || q) = true) :
    p = true ∨ q = true := by
  cases p <;> cases q <;> first | exact .inl rfl | exact .inr rfl | cases h

private theorem negative {b : Bool} (no : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases no

private theorem same_beq (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

private theorem not_other {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

private theorem every {α : Type} {L : List α} {p : α → Bool}
    (h : L.all p = true) : ∀ a, a ∈ L → p a = true := by
  induction L with
  | nil => intro _ member; cases member
  | cons x xs ih =>
    have r : (p x && xs.all p) = true := h
    intro a member
    cases member with
    | head => exact (both r).1
    | tail _ hm => exact ih (both r).2 a hm

private theorem some_item {α : Type} {L : List α} {p : α → Bool}
    (h : L.any p = true) : ∃ a, a ∈ L ∧ p a = true := by
  induction L with
  | nil => cases h
  | cons x xs ih =>
    have r : (p x || xs.any p) = true := h
    cases either r with
    | inl ok => exact ⟨x, .head _, ok⟩
    | inr more =>
      obtain ⟨a, hm, ok⟩ := ih more
      exact ⟨a, .tail _ hm, ok⟩

/-! ## Contradictory paths -/

structure Literal where
  side : Nat
  endBit : Bool

def decode (u : Nat) : Literal := ⟨u >>> 1, bit u 0⟩

/-- A rim literal implies its opposite. A source literal on a different
side rules out the opposite of the target when the spokes conflict. -/
def step (B : Board) (u v : Literal) : Bool :=
  let x := B.atEnd u.side u.endBit
  if Nat.beq u.side v.side then
    bit B.rim x && (u.endBit != v.endBit)
  else
    Nat.beq x (B.atEnd v.side (!v.endBit)) && !B.consecutive u.side v.side

/-- Intermediate literals only. The two endpoints are supplied separately. -/
def walk (B : Board) (U : Pool) (u z : Literal) : List Nat → Bool
  | [] => step B u z
  | k :: ks =>
    let v := decode k
    (U v.side && B.eligible v.side) &&
      (step B u v && walk B U v z ks)

def conflict (B : Board) (U : Pool) (i : Nat) (there back : List Nat) : Bool :=
  (U i && B.eligible i) &&
    (walk B U ⟨i,false⟩ ⟨i,true⟩ there &&
     walk B U ⟨i,true⟩ ⟨i,false⟩ back)

def Holds (B : Board) (g : Realization) (u : Literal) : Prop :=
  Blocked B g u.side ∧ g.owner u.side = u.endBit

def Found (B : Board) (g : Realization) (U : Pool) : Prop :=
  ∃ i, U i = true ∧ Available B g i

variable {B : Board} {g : Realization} {U : Pool} {u v z : Literal}
  {i j C : Nat}

theorem step_sound (law : Angles B g) (h : step B u v = true)
    (start : Holds B g u) (blocked : Blocked B g v.side) : Holds B g v := by
  refine ⟨blocked, ?_⟩
  unfold step at h
  dsimp only at h
  split at h
  · have off := law.interior u.side start.1
    rw [start.2] at off
    cases off.symm.trans (both h).1
  next different =>
    apply not_other
    intro opposite
    have diff : u.side ≠ v.side := by
      intro same
      exact different (same ▸ same_beq _)
    have meet : B.atEnd u.side (g.owner u.side) = B.atEnd v.side (g.owner v.side) := by
      rw [start.2, opposite]
      exact Nat.eq_of_beq_eq_true (both h).1
    have adjacent := law.adjacent u.side v.side start.1 blocked diff meet
    cases (negative (both h).2).symm.trans adjacent

/-- A path either supplies a free side in the pool or transmits the
charge to its last literal. -/
theorem walk_sound (path : List Nat) (law : Angles B g)
    (h : walk B U u z path = true) (start : Holds B g u)
    (last : Blocked B g z.side) : Found B g U ∨ Holds B g z := by
  induction path generalizing u with
  | nil => exact .inr (step_sound law h start last)
  | cons k ks ih =>
    let v := decode k
    change ((U v.side && B.eligible v.side) &&
      (step B u v && walk B U v z ks)) = true at h
    obtain ⟨member, eligible⟩ := both (both h).1
    obtain ⟨arc, tail⟩ := both (both h).2
    cases free : g.free v.side with
    | true => exact .inl ⟨v.side, member, eligible, free⟩
    | false => exact ih tail (step_sound law arc start ⟨eligible, free⟩)

theorem conflict_sound (law : Angles B g) {there back : List Nat}
    (h : conflict B U i there back = true) : Found B g U := by
  obtain ⟨member, eligible⟩ := both (both h).1
  obtain ⟨forward, reverse⟩ := both (both h).2
  cases free : g.free i with
  | true => exact ⟨i, member, eligible, free⟩
  | false =>
    have bad : Blocked B g i := ⟨eligible, free⟩
    cases owner : g.owner i with
    | false =>
      cases walk_sound _ law forward ⟨bad, owner⟩ bad with
      | inl found => exact found
      | inr endp => cases owner.symm.trans endp.2
    | true =>
      cases walk_sound _ law reverse ⟨bad, owner⟩ bad with
      | inl found => exact found
      | inr endp => cases owner.symm.trans endp.2

theorem no_assignment {there back : List Nat} (h : conflict B U i there back = true) :
    ¬ ∃ owner, Angles B ⟨fun j => !U j, owner⟩ := by
  intro attempt
  obtain ⟨owner, law⟩ := attempt
  obtain ⟨j, member, ok⟩ := conflict_sound law h
  have impossible : (!U j) = true := ok.2
  rw [member] at impossible
  cases impossible

/-! ## Additional forbidden sets from the density lemma -/

def has (xs : List Nat) (i : Nat) : Bool := xs.any (fun x => Nat.beq i x)

def distinct : List Nat → Bool
  | [] => true
  | x :: xs => !has xs x && distinct xs

def incidence (B : Board) (x : Nat) (i : Nat) : Bool :=
  Nat.beq x (B.atEnd i false) || Nat.beq x (B.atEnd i true)

/-- The footprint test checks distinctness, three incident sides per
site, exclusion of rim and old degree-four sites, and both opposite sites
for each side that could have expanded while still unavailable.
The fixed mask lists sides known to be unexpanded if unavailable. -/
def qualifies (B : Board) (D : Group) : Bool :=
  Nat.blt 0 D.sides.length && distinct D.sites && distinct D.sides &&
  (D.sites.all fun x =>
    !(bit B.rim x || bit B.avoid x) &&
      Nat.ble 3 (D.sides.filter (incidence B x)).length) &&
  (D.sides.all fun i =>
    B.eligible i &&
    ((has D.sites (B.atEnd i false) && has D.sites (B.atEnd i true)) &&
      (bit B.fixed i ||
        (has D.sites (byte B.poles (2*i)) && has D.sites (byte B.poles (2*i+1))))))

/-- Number of charges received at x from a list of sides. -/
def load (B : Board) (g : Realization) (x : Nat) : List Nat → Nat
  | [] => 0
  | i :: is =>
    let k := load B g x is
    if Nat.beq (B.atEnd i (g.owner i)) x then k+1 else k

def total (B : Board) (g : Realization) (edges : List Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => total B g edges xs + load B g x edges

def light (B : Board) (g : Realization) (edges : List Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => light B g edges xs + if Nat.ble (load B g x edges) 1 then 1 else 0

/-- Geometric hypothesis for arbitrary qualifying sets, independently
of the groups listed in a certificate. On a set of unavailable sides,
each old site receives at most two charges and at least three old sites
receive at most one each. The latter are provided by extreme sites in
the geometric argument. -/
def Extremes (B : Board) (g : Realization) : Prop :=
  ∀ D : Group, qualifies B D = true → (∀ i, i ∈ D.sides → Blocked B g i) →
    (∀ x, x ∈ D.sites → load B g x D.sides ≤ 2) ∧ 3 ≤ light B g D.sides D.sites

/-- Empty group lists can use the angular rules alone. -/
def Extra (B : Board) (g : Realization) : Prop := B.groups ≠ [] → Extremes B g

def excess (B : Board) (U : Pool) (D : Group) : Bool :=
  (qualifies B D && D.sides.all U) &&
    Nat.blt (2 * D.sites.length) (D.sides.length + 3)

theorem no_groups (g : Realization) (empty : B.groups = []) : Extra B g :=
  fun nonempty => False.elim (nonempty empty)

private theorem load_increases (B : Board) (g : Realization)
    (edges : List Nat) (x i : Nat) :
    load B g x edges ≤ load B g x (i :: edges) := by
  change _ ≤ if Nat.beq (B.atEnd i (g.owner i)) x then
      load B g x edges + 1 else load B g x edges
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

private theorem monotone (B : Board) (g : Realization)
    (edges sites : List Nat) (i : Nat) :
    total B g edges sites ≤ total B g (i :: edges) sites := by
  induction sites with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add ih (load_increases B g edges x i)

private theorem increase (B : Board) (g : Realization)
    (edges sites : List Nat) (i : Nat) (h : has sites (B.atEnd i (g.owner i)) = true) :
    total B g edges sites + 1 ≤ total B g (i :: edges) sites := by
  induction sites with
  | nil => cases h
  | cons x xs ih =>
    change (Nat.beq (B.atEnd i (g.owner i)) x || has xs (B.atEnd i (g.owner i))) = true at h
    change total B g edges xs + load B g x edges + 1 ≤
      total B g (i :: edges) xs + load B g x (i :: edges)
    cases either h with
    | inl head =>
      have here : load B g x (i :: edges) = load B g x edges + 1 := by
        change (if Nat.beq (B.atEnd i (g.owner i)) x then
          load B g x edges + 1 else load B g x edges) = _
        rw [if_pos head]
      rw [here]
      exact Nat.add_le_add_right (monotone B g edges xs i) (load B g x edges + 1)
    | inr tail =>
      rw [Nat.add_right_comm]
      exact Nat.add_le_add (ih tail) (load_increases B g edges x i)

private theorem lower (B : Board) (g : Realization) (edges sites : List Nat)
    (inside : ∀ i, i ∈ edges → has sites (B.atEnd i (g.owner i)) = true) :
    edges.length ≤ total B g edges sites := by
  induction edges with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    have rest := ih (fun j mem => inside j (.tail _ mem))
    exact Nat.le_trans (Nat.succ_le_succ rest) (increase B g is sites i (inside i (.head _)))

private theorem upper (B : Board) (g : Realization) (edges sites : List Nat)
    (capacity : ∀ x, x ∈ sites → load B g x edges ≤ 2) :
    total B g edges sites + light B g edges sites ≤ 2 * sites.length := by
  induction sites with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have rest := ih (fun y mem => capacity y (.tail _ mem))
    have cap : load B g x edges + (if Nat.ble (load B g x edges) 1 then 1 else 0) ≤ 2 := by
      split
      next hk => exact Nat.succ_le_succ (Nat.le_of_ble_eq_true hk)
      next => exact capacity x (.head _)
    change total B g edges xs + load B g x edges +
      (light B g edges xs + (if Nat.ble (load B g x edges) 1 then 1 else 0)) ≤
      2 * xs.length.succ
    rw [Nat.add_add_add_comm, Nat.mul_succ]
    exact Nat.add_le_add rest cap

/-- The numerical inequality is derived by counting, with no assumption
that a particular list of sides is forbidden. -/
theorem density_bound (extreme : Extremes B g) (D : Group) (ok : qualifies B D = true)
    (blocked : ∀ i, i ∈ D.sides → Blocked B g i) :
    D.sides.length + 3 ≤ 2 * D.sites.length := by
  obtain ⟨cap, three⟩ := extreme D ok blocked
  have inside : ∀ i, i ∈ D.sides → has D.sites (B.atEnd i (g.owner i)) = true := by
    intro i hi
    have present := both (both (both (every (both ok).2 i hi)).2).1
    cases g.owner i with
    | false => exact present.1
    | true => exact present.2
  exact Nat.le_trans (Nat.add_le_add (lower B g D.sides D.sites inside) three)
    (upper B g D.sides D.sites cap)

private theorem in_pool (L : List Nat) (inside : ∀ i, i ∈ L → U i = true)
    (eligible : ∀ i, i ∈ L → B.eligible i = true) :
    Found B g U ∨ ∀ i, i ∈ L → Blocked B g i := by
  induction L with
  | nil =>
    right
    intro i hi
    cases hi
  | cons a L ih =>
    cases free : g.free a with
    | true => exact .inl ⟨a, inside a (.head _), eligible a (.head _), free⟩
    | false =>
      cases ih (fun i hi => inside i (.tail _ hi)) (fun i hi => eligible i (.tail _ hi)) with
      | inl found => exact .inl found
      | inr rest =>
        right
        intro i hi
        cases hi with
        | head => exact ⟨eligible a (.head _), free⟩
        | tail _ mem => exact rest i mem

theorem excess_sound (density : Extra B g)
    (h : B.groups.any (excess B U) = true) : Found B g U := by
  obtain ⟨D, listed, ok⟩ := some_item h
  obtain ⟨qualified, included⟩ := both (both ok).1
  have eligible : ∀ i, i ∈ D.sides → B.eligible i = true :=
    fun i hi => (both (every (both qualified).2 i hi)).1
  cases in_pool (g := g) D.sides (every included) eligible with
  | inl found => exact found
  | inr blocked =>
    have nonempty : B.groups ≠ [] := by
      intro empty
      rw [empty] at listed
      cases listed
    exact False.elim (Nat.not_lt_of_ge (density_bound (density nonempty) D qualified blocked)
      (Nat.le_of_ble_eq_true (both ok).2))

/-! ## Propagating unavailable sides -/

/-- The row (i,j) occupies bit n*i+j of C. A repeated index denotes a singleton. -/
def row (B : Board) (C i j : Nat) : Bool := bit C (B.n * i + j)

def partner (B : Board) (C i j : Nat) : Bool := row B C i j || row B C j i

def seed (B : Board) (C : Nat) : Pool := fun i => row B C i i

def insert (U : Pool) (i : Nat) : Pool := fun j => Nat.beq i j || U j

def trial (B : Board) (C : Nat) (U : Pool) (i : Nat) : Pool :=
  fun j => U j || partner B C i j

inductive Test where
  | paths (side : Nat) (there back : List Nat)
  | dense

def reject (B : Board) (U : Pool) : Test → Bool
  | .paths root p q => conflict B U root p q
  | .dense => B.groups.any (excess B U)

inductive Trace where
  | done (test : Test)
  | force (i : Nat) (test : Test) (next : Trace)

def check (B : Board) (C : Nat) (U : Pool) : Trace → Bool
  | .done test => reject B U test
  | .force i test next =>
    (B.eligible i && !U i) &&
      (reject B (trial B C U i) test && check B C (insert U i) next)

def Common (B : Board) (C : Nat) (g : Realization) : Prop :=
  ∃ i j, row B C i j = true ∧ Available B g i ∧ Available B g j

def Invariant (B : Board) (C : Nat) (g : Realization) (U : Pool) : Prop :=
  ∀ i, U i = true → Available B g i → Common B C g

theorem reject_sound (law : Angles B g) (density : Extra B g)
    (t : Test) (h : reject B U t = true) : Found B g U := by
  cases t with
  | paths _ _ _ => exact conflict_sound law h
  | dense => exact excess_sound density h

theorem partner_sound (ha : Available B g i) (hb : Available B g j)
    (h : partner B C i j = true) : Common B C g := by
  cases either h with
  | inl accepted => exact ⟨i, j, accepted, ha, hb⟩
  | inr accepted => exact ⟨j, i, accepted, hb, ha⟩

theorem Invariant.force (inv : Invariant B C g U) (law : Angles B g) (density : Extra B g)
    (i : Nat) (t : Test) (h : reject B (trial B C U i) t = true) :
    Invariant B C g (insert U i) := by
  intro j member free
  cases either member with
  | inr old => exact inv j old free
  | inl same =>
    have eq : i = j := Nat.eq_of_beq_eq_true same
    subst j
    obtain ⟨k, ok, found⟩ := reject_sound law density t h
    cases either ok with
    | inl old => exact inv k old found
    | inr pair => exact partner_sound free found pair

theorem check_sound (law : Angles B g) (density : Extra B g)
    (trace : Trace) (inv : Invariant B C g U)
    (h : check B C U trace = true) : Common B C g := by
  induction trace generalizing U with
  | done t =>
    obtain ⟨i, member, available⟩ := reject_sound law density t h
    exact inv i member available
  | force i t next ih =>
    exact ih (inv.force law density i t (both (both h).2).1) (both (both h).2).2

theorem force_sound (trace : Trace) (ok : check B C (seed B C) trace = true)
    (g : Realization) (law : Angles B g) (density : Extra B g) : Common B C g :=
  check_sound law density trace (fun i single a => ⟨i,i,single,a,a⟩) ok

theorem angles_only (trace : Trace) (ok : check B C (seed B C) trace = true)
    (empty : B.groups = []) (g : Realization) (law : Angles B g) : Common B C g :=
  force_sound trace ok g law (no_groups g empty)

theorem common_turns (covered : Common B C g) {Turn : Type}
    (valid : Nat → Nat → Turn → Prop)
    (rows : ∀ i j, row B C i j = true → Available B g i → Available B g j → ∀ t, valid i j t) :
    ∃ i j, row B C i j = true ∧ Available B g i ∧ Available B g j ∧ ∀ t, valid i j t := by
  obtain ⟨a, b, member, ha, hb⟩ := covered
  exact ⟨a, b, member, ha, hb, rows a b member ha hb⟩

#print axioms step_sound
#print axioms walk_sound
#print axioms conflict_sound
#print axioms no_assignment
#print axioms density_bound
#print axioms excess_sound
#print axioms reject_sound
#print axioms Invariant.force
#print axioms check_sound
#print axioms force_sound
#print axioms angles_only
#print axioms common_turns

end InteriorCharges
