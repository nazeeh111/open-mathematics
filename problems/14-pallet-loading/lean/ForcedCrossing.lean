import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic

/-!
# Forced crossings of extended monotone runs

Coordinates are integral and intervals half open. The first and last
slots are retained. They may be clipped along the slot axis. A row
projects onto x and has slots along y. A column has these roles reversed.
The hypotheses describe a single product of two active parent corridors.
-/
namespace PalletLoading.ForcedCrossing

structure Span where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def Span.good (s : Span) : Prop := s.lo < s.hi
def Span.has (s : Span) (z : ℕ) : Prop := s.lo ≤ z ∧ z < s.hi
def Span.closed (s : Span) (z : ℕ) : Prop := s.lo ≤ z ∧ z ≤ s.hi
def Span.within (s t : Span) : Prop := t.lo ≤ s.lo ∧ s.hi ≤ t.hi
def Span.meets (s t : Span) : Prop := s.lo < t.hi ∧ t.lo < s.hi
def Span.outside (s : Span) (z : ℕ) : Prop := s.hi ≤ z ∨ z ≤ s.lo

instance (s : Span) (z : ℕ) : Decidable (s.has z) := by unfold Span.has; infer_instance
instance (s t : Span) : Decidable (s.meets t) := by unfold Span.meets; infer_instance

structure Box where
  x : Span
  y : Span
  deriving DecidableEq, Repr

structure Run where
  last : ℕ
  cut : ℕ → ℕ
  box : ℕ → Box
  up : Bool

def Run.slot (r : Run) (i : ℕ) : Span := ⟨r.cut i,r.cut (i+1)⟩
def Run.body (r : Run) : Span := ⟨r.cut 1,r.cut r.last⟩
def Run.inner (r : Run) (i : ℕ) : Prop := 0 < i ∧ i < r.last
def Run.across (r : Run) (row : Bool) (i : ℕ) : Span :=
  if row then (r.box i).x else (r.box i).y
def Run.along (r : Run) (row : Bool) (i : ℕ) : Span := r.across (!row) i

def Run.facing (r : Run) (row : Bool) : Span :=
  let l := r.across row 0
  let h := r.across row r.last
  if r.up then ⟨l.hi,h.lo⟩ else ⟨h.hi,l.lo⟩

/-- A transverse step is read from the left endpoints, as in select. -/
def Run.triple (r : Run) (row : Bool) (i : ℕ) : ℤ :=
  let a := (r.across row (i-1)).lo
  let b := (r.across row i).lo
  let c := (r.across row (i+1)).lo
  if a < b ∧ b < c then 1 else if c < b ∧ b < a then -1 else 0

/-- Adjacent transverse projections are disjoint and move consistently.
The predicate marked is shared by both axes. -/
structure Valid (r : Run) (row : Bool) (marked : Box → Prop) : Prop where
  size : 1 < r.last
  inc : ∀ i, i ≤ r.last → r.cut i < r.cut (i+1)
  good : ∀ i, i ≤ r.last → (r.across row i).good
  clipped : ∀ i, i ≤ r.last → (r.slot i).within (r.along row i)
  exactSlot : ∀ i, r.inner i → r.slot i = r.along row i
  retained : ∀ i, i ≤ r.last → (r.inner i ↔ ¬marked (r.box i))
  step : ∀ i, i < r.last →
    if r.up then (r.across row i).hi ≤ (r.across row (i+1)).lo
    else (r.across row (i+1)).hi ≤ (r.across row i).lo

variable {r q : Run} {axis : Bool} {mark : Box → Prop}

theorem Valid.cut_lt (h : Valid r axis mark) {i j : ℕ}
    (hij : i < j) (hj : j ≤ r.last+1) : r.cut i < r.cut j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have s := h.inc j (by omega)
    by_cases e : i = j
    · exact e.symm ▸ s
    exact lt_trans (ih (by omega) (by omega)) s

theorem Valid.gap (h : Valid r axis mark) {i j : ℕ} (hij : i < j) (hj : j ≤ r.last) :
    if r.up then (r.across axis i).hi ≤ (r.across axis j).lo
    else (r.across axis j).hi ≤ (r.across axis i).lo := by
  induction j with
  | zero => omega
  | succ j ih =>
    have s := h.step j (by omega)
    by_cases e : i = j
    · subst i
      exact s
    have m := ih (by omega) (by omega)
    have g := h.good j (by omega)
    unfold Span.good at g
    cases e : r.up <;> simp [e] at s m ⊢ <;> omega

theorem Valid.distinct (h : Valid r axis mark) {i j : ℕ}
    (hij : i < j) (hj : j ≤ r.last) : r.box i ≠ r.box j := by
  intro eq
  have e : r.across axis i = r.across axis j := by simp [Run.across,eq]
  have s := h.gap hij hj
  rw [e] at s
  have g := h.good j hj
  unfold Span.good at g
  split at s <;> omega

theorem Valid.body_good (h : Valid r axis mark) : r.body.good :=
  h.cut_lt h.size (by omega)

theorem Valid.slot_in_body (h : Valid r axis mark) {i : ℕ} (hi : r.inner i) :
    (r.slot i).within r.body := by
  unfold Run.inner at hi
  change r.cut 1 ≤ r.cut i ∧ r.cut (i+1) ≤ r.cut r.last
  constructor
  · by_cases e : i = 1
    · exact le_of_eq (congrArg r.cut e.symm)
    exact le_of_lt (h.cut_lt (by omega) (by omega))
  · by_cases e : i+1 = r.last
    · exact le_of_eq (congrArg r.cut e)
    exact le_of_lt (h.cut_lt (by omega) (by omega))

theorem Valid.in_facing (h : Valid r axis mark) {i : ℕ} (hi : r.inner i) :
    (r.across axis i).within (r.facing axis) := by
  have a := h.gap hi.1 (Nat.le_of_lt hi.2)
  have b := h.gap hi.2 le_rfl
  unfold Span.within
  cases e : r.up <;> simp [Run.facing,e] at a b ⊢ <;> omega

theorem Valid.triple_eq (h : Valid r axis mark) {i : ℕ} (hi : r.inner i) :
    r.triple axis i = if r.up then 1 else -1 := by
  unfold Run.inner at hi
  have l := h.gap (show i-1 < i by omega) (by omega)
  have u := h.gap (show i < i+1 by omega) (by omega)
  have a := h.good (i-1) (by omega)
  have b := h.good i (by omega)
  have c := h.good (i+1) (by omega)
  unfold Span.good at a b c
  cases e : r.up <;> simp [e,Run.triple] at l u ⊢ <;> split_ifs <;> omega

private theorem changeAt (P : ℕ → Prop) (n : ℕ) (h0 : P 0) (hn : ¬ P n) :
    ∃ i, i < n ∧ P i ∧ ¬ P (i+1) := by
  classical
  induction n with
  | zero => exact False.elim (hn h0)
  | succ n ih =>
    by_cases h : P n
    · exact ⟨n,by omega,h,hn⟩
    obtain ⟨i,hi,p,b⟩ := ih h
    exact ⟨i,by omega,p,b⟩

theorem Valid.locate (h : Valid r axis mark) {x : ℕ} (hx : r.body.has x) :
    ∃ i, r.inner i ∧ (r.slot i).has x := by
  change r.cut 1 ≤ x ∧ x < r.cut r.last at hx
  have h0 : r.cut 0 < r.cut 1 := h.inc 0 (by omega)
  obtain ⟨i,hi,l,u⟩ := changeAt (fun j => r.cut j ≤ x) r.last (by omega) (by omega)
  refine ⟨i,⟨?_,hi⟩,l,by exact lt_of_not_ge u⟩
  apply Nat.pos_of_ne_zero
  intro e
  subst i
  exact u hx.1

/-- A free square is distinguished by its coordinates, a target by its box. -/
inductive Piece where
  | free (x y : ℕ)
  | target (b : Box)
  deriving DecidableEq, Repr

def rowOwner (r : Run) (i x y : ℕ) : Piece :=
  if (r.across true i).has x then .target (r.box i) else .free x y
def colOwner (q : Run) (j x y : ℕ) : Piece :=
  if (q.across false j).has y then .target (q.box j) else .free x y

/-- Actual agreement of the two scans throughout their common parent cell. -/
def Compatible (r q : Run) : Prop :=
  ∀ i j, i ≤ r.last → j ≤ q.last → ∀ x y,
    (q.slot j).has x → (r.slot i).has y → rowOwner r i x y = colOwner q j x y

def Shared (r q : Run) (i j : ℕ) : Prop :=
  r.inner i ∧ q.inner j ∧ r.box i = q.box j

def Blocked (r q : Run) : Prop :=
  ∀ i j, Shared r q i j → r.triple true i * q.triple false j = -1

def Candidate (r q : Run) : Prop :=
  r.up ≠ q.up ∧ (r.facing true).meets q.body ∧ (q.facing false).meets r.body

instance (r q : Run) : Decidable (Candidate r q) := by unfold Candidate; infer_instance

theorem shared_candidate (hr : Valid r true mark) (hq : Valid q false mark)
    (hb : Blocked r q) {i j : ℕ} (h : Shared r q i j) : Candidate r q := by
  obtain ⟨hi,hj,e⟩ := h
  have b := hb i j ⟨hi,hj,e⟩
  rw [hr.triple_eq hi,hq.triple_eq hj] at b
  have x : r.across true i = q.slot j := by
    rw [hq.exactSlot j hj]
    simp [Run.along,Run.across,e]
  have y : q.across false j = r.slot i := by
    rw [hr.exactSlot i hi]
    simp [Run.along,Run.across,e]
  have ex := hr.in_facing hi
  have ey := hq.in_facing hj
  have ix := hq.slot_in_body hj
  have iy := hr.slot_in_body hi
  have gx := hr.good i (Nat.le_of_lt hi.2)
  have gy := hq.good j (Nat.le_of_lt hj.2)
  rw [x] at ex gx
  rw [y] at ey gy
  unfold Span.within Span.good at *
  refine ⟨?_,?_,?_⟩
  · intro z
    rw [z] at b
    split at b <;> omega
  · unfold Span.meets
    omega
  · unfold Span.meets
    omega

def Miss (r q : Run) : Prop := ¬ ∃ i j, Shared r q i j

theorem Span.common_cell {x y : Span} (gx : x.good) (gy : y.good) (h : x.meets y) :
    ∃ z, x.has z ∧ y.has z := by
  unfold Span.good at gx gy
  unfold Span.meets at h
  refine ⟨max x.lo y.lo,?_⟩
  unfold Span.has
  omega

/-- Even the clipped end slots cannot hit the opposite run when the
two hidden lists have no common entry. A positive overlap supplies one
cell, so that compatibility identifies the two boxes. -/
theorem no_row_hit (hr : Valid r true mark) (hq : Valid q false mark)
    (hc : Compatible r q) (miss : Miss r q) (i : ℕ) (hi : i ≤ r.last) :
    ¬ (r.across true i).meets q.body := by
  intro meet
  obtain ⟨x,hx,xb⟩ := Span.common_cell (hr.good i hi) hq.body_good meet
  obtain ⟨j,hj,hxj⟩ := hq.locate xb
  have yi : (r.slot i).has (r.cut i) := ⟨le_rfl,hr.inc i hi⟩
  have eq := hc i j hi (Nat.le_of_lt hj.2) x (r.cut i) hxj yi
  have be : r.box i = q.box j := by
    simp only [rowOwner,colOwner,if_pos hx] at eq
    split at eq
    · exact Piece.target.inj eq
    · contradiction
  have un : ¬ mark (q.box j) := (hq.retained j (Nat.le_of_lt hj.2)).mp hj
  have ri := (hr.retained i hi).mpr (by rw [be]; exact un)
  exact miss ⟨i,j,ri,hj,be⟩

theorem no_col_hit (hr : Valid r true mark) (hq : Valid q false mark)
    (hc : Compatible r q) (miss : Miss r q) (j : ℕ) (hj : j ≤ q.last) :
    ¬ (q.across false j).meets r.body := by
  intro meet
  obtain ⟨y,hy,yb⟩ := Span.common_cell (hq.good j hj) hr.body_good meet
  obtain ⟨i,hi,hyi⟩ := hr.locate yb
  have xj : (q.slot j).has (q.cut j) := ⟨le_rfl,hq.inc j hj⟩
  have eq := hc i j (Nat.le_of_lt hi.2) hj (q.cut j) y xj hyi
  have be : r.box i = q.box j := by
    simp only [rowOwner,colOwner,if_pos hy] at eq
    split at eq
    · exact Piece.target.inj eq
    · contradiction
  have un : ¬ mark (r.box i) := (hr.retained i (Nat.le_of_lt hi.2)).mp hi
  have qi := (hq.retained j hj).mpr (by rw [← be]; exact un)
  exact miss ⟨i,j,hi,qi,be⟩

def bit (p : Span) (x : ℕ) : ℤ := if p.hi ≤ x then 1 else 0

def jump (r : Run) (axis : Bool) (i x : ℕ) : ℤ :=
  bit (r.across axis (i+1)) x - bit (r.across axis i) x

def turn (up : Bool) : ℤ := if up then -1 else 1

/-- The cut is internal to the extended list but can be an endpoint of
the open run. Every cut coordinate of the closed opposite run works. -/
structure SwitchAt (r : Run) (axis : Bool) (band : Span) (i : ℕ) : Prop where
  beforeLast : i < r.last
  closedCut : r.body.closed (r.cut (i+1))
  outside : ∀ x, band.closed x →
    (r.across axis i).outside x ∧ (r.across axis (i+1)).outside x
  delta : ∀ x, band.closed x → jump r axis i x = turn r.up

theorem switch_exists (hr : Valid r axis mark) {band : Span}
    (meet : (r.facing axis).meets band)
    (avoid : ∀ i, i ≤ r.last → ¬ (r.across axis i).meets band) :
    ∃ i, SwitchAt r axis band i := by
  let left := fun i => (r.across axis i).hi ≤ band.lo
  let right := fun i => band.hi ≤ (r.across axis i).lo
  have separated (i : ℕ) (hi : i ≤ r.last) : left i ∨ right i := by
    have h := avoid i hi
    unfold Span.meets at h
    dsimp only [left,right]
    omega
  have g₀ := hr.good 0 (Nat.zero_le _)
  have gn := hr.good r.last le_rfl
  unfold Span.good at g₀ gn
  let start := fun i => if r.up then left i else right i
  have h0 : start 0 := by
    have side := separated 0 (Nat.zero_le _)
    cases e : r.up <;> simp only [Run.facing,e,Span.meets,start,left,right] at meet side ⊢ <;>
      simp at meet ⊢ <;> omega
  have hn : ¬ start r.last := by
    cases e : r.up <;> simp [Run.facing,e,Span.meets,start,left,right] at meet ⊢ <;> omega
  obtain ⟨i,hi,prev,post⟩ := changeAt start r.last h0 hn
  have side := separated (i+1) hi
  have g := hr.good i (Nat.le_of_lt hi)
  have g' := hr.good (i+1) hi
  unfold Span.good at g g'
  refine ⟨i,hi,?_,?_,?_⟩
  · change r.cut 1 ≤ r.cut (i+1) ∧ r.cut (i+1) ≤ r.cut r.last
    constructor
    · by_cases h : i = 0
      · subst i
        exact le_rfl
      exact le_of_lt (hr.cut_lt (by omega) (by omega))
    · by_cases h : i+1 = r.last
      · exact le_of_eq (congrArg r.cut h)
      exact le_of_lt (hr.cut_lt (by omega) (by omega))
  · intro x hx
    unfold Span.closed at hx
    unfold Span.outside
    cases e : r.up <;> simp [start,left,right,e] at prev post side <;> omega
  · intro x hx
    unfold Span.closed at hx
    cases e : r.up <;> simp [start,left,right,e,jump,bit,turn] at prev post side ⊢ <;>
      split_ifs <;> omega

/-- Four pairwise distinct pieces, in SW, SE, NW, NE order. -/
def Distinct (a b c d : Piece) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Four (r : Run) (i x y : ℕ) : Prop :=
  Distinct (rowOwner r i (x-1) (y-1)) (rowOwner r i x (y-1))
    (rowOwner r (i+1) (x-1) y) (rowOwner r (i+1) x y)

/-- The geometric corner test is required only when all four pieces
are different. The scans agree on ownership by Compatible. -/
def Safe (r q : Run) : Prop :=
  ∀ i j, i < r.last → j < q.last →
    Four r i (q.cut (j+1)) (r.cut (i+1)) →
    0 ≤ jump r true i (q.cut (j+1)) * jump q false j (r.cut (i+1))

private theorem beside {i x : ℕ} (y : ℕ) (hx : 0 < x)
    (clear : (r.across true i).outside x) :
    rowOwner r i (x-1) y ≠ rowOwner r i x y := by
  have neq : x-1 ≠ x := by omega
  by_cases a : (r.across true i).has (x-1)
  · have b : ¬ (r.across true i).has x := by
      unfold Span.outside at clear
      unfold Span.has at a ⊢
      omega
    simp [rowOwner,a,b]
  by_cases b : (r.across true i).has x <;> simp [rowOwner,a,b,neq]

private theorem acrossRows {i y : ℕ} (x z : ℕ) (hy : 0 < y)
    (diff : r.box i ≠ r.box (i+1)) :
    rowOwner r i x (y-1) ≠ rowOwner r (i+1) z y := by
  have neq : y-1 ≠ y := by omega
  by_cases a : (r.across true i).has x <;>
    by_cases b : (r.across true (i+1)).has z <;> simp [rowOwner,a,b,neq,diff]

theorem four_at_switch (hr : Valid r true mark) (hq : Valid q false mark)
    {i j : ℕ} (a : SwitchAt r true q.body i) (b : SwitchAt q false r.body j) :
    Four r i (q.cut (j+1)) (r.cut (i+1)) := by
  have hx : 0 < q.cut (j+1) := lt_of_le_of_lt (Nat.zero_le _) (hq.inc j (Nat.le_of_lt b.beforeLast))
  have hy : 0 < r.cut (i+1) := lt_of_le_of_lt (Nat.zero_le _) (hr.inc i (Nat.le_of_lt a.beforeLast))
  have diff := hr.distinct (show i < i+1 by omega) a.beforeLast
  obtain ⟨lower,upper⟩ := a.outside _ b.closedCut
  exact ⟨beside _ hx lower,acrossRows _ _ hy diff,acrossRows _ _ hy diff,
    acrossRows _ _ hy diff,acrossRows _ _ hy diff,beside _ hx upper⟩

theorem missed_crossing (hr : Valid r true mark) (hq : Valid q false mark)
    (hc : Compatible r q) (test : Candidate r q) (miss : Miss r q) :
    ∃ i j, i < r.last ∧ j < q.last ∧
      r.body.closed (r.cut (i+1)) ∧ q.body.closed (q.cut (j+1)) ∧
      Four r i (q.cut (j+1)) (r.cut (i+1)) ∧
      jump r true i (q.cut (j+1)) * jump q false j (r.cut (i+1)) = -1 := by
  obtain ⟨opp,x,y⟩ := test
  obtain ⟨i,a⟩ := switch_exists hr x (no_row_hit hr hq hc miss)
  obtain ⟨j,b⟩ := switch_exists hq y (no_col_hit hr hq hc miss)
  refine ⟨i,j,a.beforeLast,b.beforeLast,a.closedCut,b.closedCut,four_at_switch hr hq a b,?_⟩
  rw [a.delta _ b.closedCut,b.delta _ a.closedCut]
  cases e : r.up <;> cases f : q.up <;> simp [turn,e,f] at opp ⊢

/-- The stronger facing-side criterion, including switches on either
endpoint of a hidden run, assuming only the local corridor data. -/
theorem forced_iff (hr : Valid r true mark) (hq : Valid q false mark)
    (hc : Compatible r q) (hs : Safe r q) (hb : Blocked r q) :
    Candidate r q ↔ ∃ i j, Shared r q i j := by
  constructor
  · intro test
    apply Classical.byContradiction
    intro miss
    obtain ⟨i,j,hi,hj,_,_,four,bad⟩ := missed_crossing hr hq hc test miss
    have good := hs i j hi hj four
    rw [bad] at good
    omega
  · rintro ⟨i,j,share⟩
    exact shared_candidate hr hq hb share

theorem Valid.cut_order (h : Valid r axis mark) {i j : ℕ}
    (hi : i ≤ r.last) (hj : j ≤ r.last) : r.cut i < r.cut j ↔ i < j := by
  constructor
  · intro e
    by_cases lt : j < i
    · have := h.cut_lt lt (by omega)
      omega
    by_cases eq : i = j
    · rw [eq] at e
      omega
    omega
  · intro lt
    exact h.cut_lt lt (by omega)

theorem Valid.across_order (h : Valid r axis mark) {i j : ℕ}
    (hi : i ≤ r.last) (hj : j ≤ r.last) :
    (r.across axis i).lo < (r.across axis j).lo ↔
      (r.up = true ∧ i < j) ∨ (r.up = false ∧ j < i) := by
  have gi := h.good i hi
  have gj := h.good j hj
  unfold Span.good at gi gj
  rcases lt_trichotomy i j with lt | eq | gt
  · have ord := h.gap lt hj
    cases e : r.up <;> simp [e] at ord ⊢ <;> omega
  · subst i
    simp
  · have ord := h.gap gt hi
    cases e : r.up <;> simp [e] at ord ⊢ <;> omega

theorem shared_coords (hr : Valid r true mark) (hq : Valid q false mark)
    {i j : ℕ} (h : Shared r q i j) :
    (r.across true i).lo = q.cut j ∧ (q.across false j).lo = r.cut i := by
  have hx := hq.exactSlot j h.2.1
  have hy := hr.exactSlot i h.1
  have ex := congrArg Span.lo hx
  have ey := congrArg Span.lo hy
  simp only [Run.slot,Run.along,Run.across,h.2.2] at ex ey ⊢
  exact ⟨ex.symm,ey.symm⟩

/-- Two shared entries would give the same relative order along both
runs, whereas the blocked triples require opposite directions. -/
theorem shared_unique (hr : Valid r true mark) (hq : Valid q false mark)
    (hb : Blocked r q) {i j i' j' : ℕ} (a : Shared r q i j) (b : Shared r q i' j') :
    i = i' ∧ j = j' := by
  obtain ⟨x,y⟩ := shared_coords hr hq a
  obtain ⟨x',y'⟩ := shared_coords hr hq b
  have opp := (shared_candidate hr hq hb a).1
  have hi := Nat.le_of_lt a.1.2
  have hj := Nat.le_of_lt a.2.1.2
  have hi' := Nat.le_of_lt b.1.2
  have hj' := Nat.le_of_lt b.2.1.2
  have u := hr.across_order hi hi'
  have v := hq.across_order hj hj'
  have w := hr.across_order hi' hi
  have z := hq.across_order hj' hj
  rw [x,x',hq.cut_order hj hj'] at u
  rw [y,y',hr.cut_order hi hi'] at v
  rw [x',x,hq.cut_order hj' hj] at w
  rw [y',y,hr.cut_order hi' hi] at z
  cases e : r.up <;> cases f : q.up <;> simp [e,f] at opp u v w z <;> omega

theorem forced_unique_iff (hr : Valid r true mark) (hq : Valid q false mark)
    (hc : Compatible r q) (hs : Safe r q) (hb : Blocked r q) :
    Candidate r q ↔ ∃! ij : ℕ × ℕ, Shared r q ij.1 ij.2 := by
  rw [forced_iff hr hq hc hs hb]
  constructor
  · rintro ⟨i,j,h⟩
    refine ⟨(i,j),h,?_⟩
    intro xy hxy
    obtain ⟨u,v⟩ := shared_unique hr hq hb hxy h
    exact Prod.ext u v
  · rintro ⟨⟨i,j⟩,h,_⟩
    exact ⟨i,j,h⟩

#print axioms Valid.triple_eq
#print axioms switch_exists
#print axioms four_at_switch
#print axioms missed_crossing
#print axioms forced_iff
#print axioms shared_unique
#print axioms forced_unique_iff

end PalletLoading.ForcedCrossing
