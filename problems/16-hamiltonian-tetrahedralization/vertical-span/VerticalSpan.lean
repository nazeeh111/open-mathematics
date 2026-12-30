import Std

/-!
A finite-state lower bound for the marked fan problem.
The geometric reduction to consecutive chambers is in the paper.
No geometric predicates are hidden inside the definitions below.
-/
namespace VerticalSpan

/-- Mark an occupied chamber by true. The preceding run has odd
    length exactly when the running flag is true. -/
def groups : Bool → List Bool → Nat
  | _, [] => 0
  | odd, true :: tail => (!odd).toNat + groups (!odd) tail
  | _, false :: tail => groups false tail

/-- An incident link is required at each occupied chamber.
    The leftmost link is provided separately and is not counted here. -/
inductive Covers : Bool → List Bool → Nat → Prop
  | nil (left : Bool) : Covers left [] 0
  | cons {left bit right : Bool} {tail : List Bool} {n : Nat}
      (incident : bit = true → left = true ∨ right = true)
      (rest : Covers right tail n) :
      Covers left (bit :: tail) (right.toNat + n)

theorem compareGroups (bits : List Bool) :
    groups true bits ≤ groups false bits ∧
    groups false bits ≤ 1 + groups true bits := by
  induction bits with
  | nil => simp [groups]
  | cons b bs ih => cases b <;> simp [groups] <;> omega

theorem groups_lower {left : Bool} {bits : List Bool} {n : Nat}
    (h : Covers left bits n) : groups left bits ≤ n := by
  induction h with
  | nil => simp [groups]
  | @cons l u r rest n incident _ ih =>
    have cmp := compareGroups rest
    cases l <;> cases u <;> cases r <;> simp_all [groups] <;> omega

theorem groups_witness (left : Bool) (bits : List Bool) :
    Covers left bits (groups left bits) := by
  induction bits generalizing left with
  | nil => exact .nil left
  | cons b bs ih =>
    cases b
    · simpa [groups] using Covers.cons (left := left) (bit := false)
        (right := false) (by simp) (ih false)
    · exact Covers.cons (left := left) (bit := true) (right := !left)
        (by cases left <;> simp) (ih (!left))

theorem incident_optimum (bits : List Bool) :
    Covers false bits (groups false bits) ∧
    ∀ l n, Covers l bits n → groups false bits ≤ l.toNat + n := by
  refine ⟨groups_witness _ _, ?_⟩
  intro l n h
  have a := groups_lower h
  have b := compareGroups bits
  cases l <;> simp_all <;> omega

/-- Each position records its vertical mark and whether its right
    section was lost. The bit before position one is false. -/
abbrev Steps := List (Bool × Bool)

def chambers : Bool → Steps → List Bool
  | _, [] => []
  | _, (_, true) :: t => chambers true t
  | prev, (mark, false) :: t => (prev || mark) :: chambers false t

def lostSeams : Steps → Nat
  | [] => 0
  | (_, z) :: t => z.toNat + lostSeams t

def lostCells : Bool → Steps → Nat
  | _, [] => 0
  | prev, (_, z) :: t => (prev || z).toNat + lostCells z t

def endsClosed : Bool → Steps → Bool
  | prev, [] => !prev
  | _, (_, z) :: t => endsClosed z t

structure Prices where
  seam : Nat
  cell : Nat
  group : Nat
  block : Nat
  deriving Repr

def total (p : Prices) (prev odd : Bool) (s : Steps) : Nat :=
  p.seam * lostSeams s + p.cell * lostCells prev s +
    p.group * groups odd (chambers prev s)

def nextOdd (prev odd mark z : Bool) : Bool :=
  if z then odd else (prev || mark) && !odd

def payment (p : Prices) (prev odd mark z : Bool) : Nat :=
  p.seam * z.toNat + p.cell * (prev || z).toNat +
    p.group * (!z && (prev || mark) && !odd).toNat

theorem total_cons (p : Prices) (prev odd mark z : Bool) (s : Steps) :
    total p prev odd ((mark,z)::s) =
    payment p prev odd mark z + total p z (nextOdd prev odd mark z) s := by
  cases prev <;> cases odd <;> cases mark <;> cases z <;>
    simp [payment, nextOdd, total, lostSeams, lostCells, groups, chambers, Nat.mul_add] <;>
    omega

/-- Four potential values, indexed first by the incoming seam bit,
    then by the parity bit. -/
structure Quad where
  ff : Nat
  ft : Nat
  tf : Nat
  tt : Nat
  deriving Repr

def atState (v : Quad) (prev odd : Bool) :=
  if prev then (if odd then v.tt else v.tf)
  else (if odd then v.ft else v.ff)

def allBits (f : Bool → Bool) := f false && f true

theorem allBits_sound {f : Bool → Bool} (h : allBits f = true) (z : Bool) :
    f z = true := by
  cases z
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

def check (p : Prices) : List Bool → List Quad → Quad → Quad → Bool
  | [], [], v, w => allBits fun y => allBits fun a => decide (atState v y a ≤ atState w y a)
  | x :: xs, v :: vs, u, w =>
      (allBits fun y => allBits fun a => allBits fun z =>
        decide (atState u y a ≤ payment p y a x z + atState v z (nextOdd y a x z))) &&
      check p xs vs v w
  | _, _, _, _ => false

theorem chain {p : Prices} {word : List Bool} {proofTable : List Quad}
    {u w : Quad} (valid : check p word proofTable u w = true)
    (tail : List Bool) (extra : Nat)
    (rest : ∀ (s : Steps) y a, s.map Prod.fst = tail → endsClosed y s = true →
      atState w y a + extra ≤ total p y a s + p.group)
    (s : Steps) (y a : Bool) (shape : s.map Prod.fst = word ++ tail)
    (closed : endsClosed y s = true) :
    atState u y a + extra ≤ total p y a s + p.group := by
  induction word generalizing s y a proofTable u with
  | nil =>
    cases proofTable with
    | cons => simp [check] at valid
    | nil =>
      simp only [check] at valid
      have h : atState u y a ≤ atState w y a :=
        of_decide_eq_true (allBits_sound (allBits_sound valid y) a)
      simp only [List.nil_append] at shape
      have h' := rest s y a shape closed
      omega
  | cons x xs ih =>
    cases proofTable with
    | nil => simp [check] at valid
    | cons v vs =>
      cases s with
      | nil => simp at shape
      | cons step t =>
        obtain ⟨mark,z⟩ := step
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at shape
        obtain ⟨rfl,shape⟩ := shape
        simp only [check, Bool.and_eq_true] at valid
        have h : atState u y a ≤ payment p y a mark z +
            atState v z (nextOdd y a mark z) :=
          of_decide_eq_true (allBits_sound (allBits_sound (allBits_sound valid.1 y) a) z)
        have h' := ih valid.2 t z (nextOdd y a mark z) shape closed
        rw [total_cons]
        omega

def marked : List Bool :=
  [true,false,true,true,false,true,false,true,false,true,false,true]

def period : List Bool := marked ++ [false,false,false]

/-- k indexes the pattern with k+1 copies. -/
def repeated : Nat → List Bool
  | 0 => marked
  | k+1 => period ++ repeated k

def start (p : Prices) : Quad :=
  ⟨p.block+p.group, p.block, p.block+p.group, p.block⟩

def credit (p : Prices) : Quad := ⟨p.group, 0, p.group, 0⟩

def stop (p : Prices) : Quad :=
  ⟨p.group, p.group, p.block+p.group, p.block+p.group⟩

theorem repeated_bound {p : Prices} {last middle : List Quad}
    (h1 : check p marked last (start p) (stop p) = true)
    (h2 : check p period middle (start p) (credit p) = true)
    (k : Nat) (s : Steps) (y a : Bool)
    (shape : s.map Prod.fst = repeated k) (closed : endsClosed y s = true) :
    atState (credit p) y a + (k+1)*p.block ≤ total p y a s + p.group := by
  have shift : ∀ y a, atState (start p) y a = p.block + atState (credit p) y a := by
    intro y a
    cases y <;> cases a <;> simp [start, credit, atState]
  induction k generalizing s y a with
  | zero =>
    have empty : ∀ t : Steps, ∀ z o, t.map Prod.fst = [] → endsClosed z t = true →
        atState (stop p) z o + 0 ≤ total p z o t + p.group := by
      intro t z o nilTest final
      cases t with
      | cons => simp at nilTest
      | nil =>
        cases z <;> cases o <;>
          simp_all [endsClosed, atState, stop]
    have h := chain h1 [] 0 empty s y a (by simpa [repeated] using shape) closed
    rw [shift] at h
    simp only [Nat.zero_add, Nat.one_mul]
    omega
  | succ k ih =>
    have h := chain h2 (repeated k) ((k+1)*p.block) ih s y a shape closed
    rw [shift] at h
    rw [Nat.succ_mul (k+1)]
    omega

def seamPrice : Prices := ⟨1,0,3,13⟩

def seamMiddle : List Quad :=
  [⟨14,13,15,13⟩,⟨14,12,14,12⟩,⟨13,11,13,11⟩,⟨11,10,12,10⟩,
   ⟨11,9,11,9⟩,⟨9,8,10,8⟩,⟨9,7,9,7⟩,⟨7,6,8,6⟩,
   ⟨7,5,7,5⟩,⟨6,4,6,4⟩,⟨6,3,6,3⟩,⟨3,3,5,3⟩,
   ⟨3,2,4,2⟩,⟨3,1,3,1⟩,⟨3,0,3,0⟩]

def seamLast : List Quad :=
  [⟨14,13,15,13⟩,⟨14,12,14,12⟩,⟨13,11,13,11⟩,⟨11,10,12,10⟩,
   ⟨11,9,11,9⟩,⟨9,8,10,8⟩,⟨9,7,9,7⟩,⟨7,6,8,6⟩,
   ⟨7,5,7,5⟩,⟨6,4,6,4⟩,⟨6,3,6,3⟩,⟨3,3,16,16⟩]

theorem seam_table :
    check seamPrice marked seamLast (start seamPrice) (stop seamPrice) = true ∧
    check seamPrice period seamMiddle (start seamPrice) (credit seamPrice) = true := by
  decide

def cellPrice : Prices := ⟨0,1,2,12⟩

def cellMiddle : List Quad :=
  [⟨12,12,14,13⟩,⟨12,12,13,12⟩,⟨12,10,12,11⟩,⟨10,10,11,10⟩,
   ⟨10,8,10,9⟩,⟨8,8,9,8⟩,⟨8,6,8,7⟩,⟨6,6,7,6⟩,
   ⟨6,4,6,5⟩,⟨4,4,5,4⟩,⟨4,2,5,3⟩,⟨2,2,5,3⟩,
   ⟨2,2,4,2⟩,⟨2,1,3,1⟩,⟨2,0,2,0⟩]

def cellLast : List Quad :=
  [⟨12,12,14,13⟩,⟨12,12,13,12⟩,⟨12,10,12,11⟩,⟨10,10,11,10⟩,
   ⟨10,8,10,9⟩,⟨8,8,9,8⟩,⟨8,6,8,7⟩,⟨6,6,7,6⟩,
   ⟨6,4,6,5⟩,⟨4,4,5,4⟩,⟨4,2,5,3⟩,⟨2,2,14,14⟩]

theorem cell_table :
    check cellPrice marked cellLast (start cellPrice) (stop cellPrice) = true ∧
    check cellPrice period cellMiddle (start cellPrice) (credit cellPrice) = true := by
  decide

def bothPrice : Prices := ⟨1,1,5,26⟩

def bothMiddle : List Quad :=
  [⟨26,26,29,26⟩,⟨26,24,27,24⟩,⟨25,21,25,22⟩,⟨21,20,23,20⟩,
   ⟨21,17,21,18⟩,⟨17,16,19,16⟩,⟨17,13,17,14⟩,⟨13,12,15,12⟩,
   ⟨13,10,13,10⟩,⟨10,8,11,8⟩,⟨10,5,11,6⟩,⟨5,5,10,6⟩,
   ⟨5,4,8,4⟩,⟨5,2,6,2⟩,⟨5,0,5,0⟩]

def bothLast : List Quad :=
  [⟨26,26,29,26⟩,⟨26,24,27,24⟩,⟨25,21,25,22⟩,⟨21,20,23,20⟩,
   ⟨21,17,21,18⟩,⟨17,16,19,16⟩,⟨17,13,17,14⟩,⟨13,12,15,12⟩,
   ⟨13,10,13,10⟩,⟨10,8,11,8⟩,⟨10,5,11,6⟩,⟨5,5,31,31⟩]

theorem both_table :
    check bothPrice marked bothLast (start bothPrice) (stop bothPrice) = true ∧
    check bothPrice period bothMiddle (start bothPrice) (credit bothPrice) = true := by
  decide

/-- For every deletion mask on k+1 copies that costs at most 3(k+1)
    link groups, three sharp lower bounds hold simultaneously. -/
theorem repeated_losses (k : Nat) (s : Steps)
    (word : s.map Prod.fst = repeated k) (closed : endsClosed false s = true)
    (budget : groups false (chambers false s) ≤ 3*(k+1)) :
    4*(k+1) ≤ lostSeams s ∧
    6*(k+1) ≤ lostCells false s ∧
    11*(k+1) ≤ lostSeams s + lostCells false s := by
  have h := repeated_bound seam_table.1 seam_table.2 k s false false word closed
  have g := repeated_bound cell_table.1 cell_table.2 k s false false word closed
  have w := repeated_bound both_table.1 both_table.2 k s false false word closed
  simp [atState, credit, total, seamPrice, cellPrice, bothPrice] at h g w
  omega


/-- Weighted decision recurrence. The two prices can vary by position. -/
structure Site where
  mark : Bool
  cellPrice : Nat
  seamPrice : Nat

abbrev Plan := List (Site × Bool)

def decode (t : Plan) : Steps := t.map fun (p,z) => (p.mark,z)

def localFee (p : Site) (prev z : Bool) : Nat :=
  (prev || z).toNat * p.cellPrice + z.toNat * p.seamPrice

def amount : Bool → Plan → Nat
  | _, [] => 0
  | prev, (p,z) :: rest => localFee p prev z + amount z rest

def spent (prev odd mark z : Bool) : Nat :=
  (!z && (prev || mark) && !odd).toNat

theorem groups_cons (p : Site) (prev odd z : Bool) (s : Plan) :
    groups odd (chambers prev (decode ((p,z) :: s))) =
      spent prev odd p.mark z +
      groups (nextOdd prev odd p.mark z) (chambers z (decode s)) := by
  cases p with
  | mk m a b =>
    cases prev <;> cases odd <;> cases m <;> cases z <;>
      simp [decode, spent, nextOdd, chambers, groups]

def bitsAny (f : Bool → Bool) : Bool := f false || f true

theorem bitsAny_iff (f : Bool → Bool) :
    bitsAny f = true ↔ ∃ z, f z = true := by
  simp only [bitsAny, Bool.or_eq_true]
  constructor
  · rintro (a | b)
    · exact ⟨false,a⟩
    · exact ⟨true,b⟩
  · rintro ⟨z,h⟩
    cases z
    · exact Or.inl h
    · exact Or.inr h

def can : List Site → Bool → Bool → Nat → Nat → Bool
  | [], prev, _, _, _ => !prev
  | p :: sites, prev, odd, q, c =>
    bitsAny fun z =>
      decide (spent prev odd p.mark z ≤ q) &&
      decide (localFee p prev z ≤ c) &&
      can sites z (nextOdd prev odd p.mark z)
        (q - spent prev odd p.mark z) (c - localFee p prev z)

theorem can_iff (sites : List Site) (prev odd : Bool) (q c : Nat) :
    can sites prev odd q c = true ↔
      ∃ t : Plan, t.map Prod.fst = sites ∧ endsClosed prev (decode t) = true ∧
        groups odd (chambers prev (decode t)) ≤ q ∧ amount prev t ≤ c := by
  induction sites generalizing prev odd q c with
  | nil =>
    simp [can, decode, chambers, groups, amount, endsClosed]
  | cons p sites ih =>
    rw [can, bitsAny_iff]
    constructor
    · rintro ⟨z,h⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hq,hc⟩,hn⟩ := h
      obtain ⟨t,labels,valid,groupBound,priceBound⟩ := (ih _ _ _ _).mp hn
      refine ⟨(p,z)::t, by simp [labels], valid, ?_, ?_⟩
      · rw [groups_cons]
        omega
      · rw [amount]
        omega
    · rintro ⟨t,labels,valid,groupBound,priceBound⟩
      cases t with
      | nil => simp at labels
      | cons head tail =>
        obtain ⟨p',z⟩ := head
        simp only [List.map_cons, List.cons.injEq] at labels
        obtain ⟨rfl,labels⟩ := labels
        rw [groups_cons] at groupBound
        rw [amount] at priceBound
        refine ⟨z, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by omega, by omega⟩, (ih _ _ _ _).mpr ?_⟩
        exact ⟨tail, labels, valid, by omega, by omega⟩

#print axioms can_iff

#print axioms incident_optimum
#print axioms total_cons
#print axioms chain
#print axioms repeated_bound
#print axioms seam_table
#print axioms cell_table
#print axioms both_table
#print axioms repeated_losses
end VerticalSpan
