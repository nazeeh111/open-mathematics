import SplitRules

/-! The exterior opens at one reflex corner. The two artificial
convex corners account for the two otherwise missing incident gaps. -/
namespace Morgan.Sweep
open Disk

inductive Event where
  | turn (openLeft : Bool) (outer inner : Nat)
  | change (d : Int) (a b : Nat)
deriving Repr, DecidableEq

def Event.marks : Event → List Mark
  | .turn op i j => if i = j then [.fork op i j] else [.fork op i j,.cap op i j]
  | .change d a b => [.pulse false d a b,.pulse true d a b]

def Event.positive : Event → Prop
  | .turn _ i j | .change _ i j => i ≠ 0 ∧ j ≠ 0

abbrev Appointment := Int × Event

def amount (q : Price) (a : Appointment) : Int := bill a.2.marks (q a.1)

def blank := gap 0 0 0

def cutOpen (o : Outline) := Mark.fork true (o.col o.size) (o.col 2)

/-- A record of the two visits, stated as a multiset identity.
The time argument lets paired visits be distinguished from two
unrelated marks on the same columns. -/
structure Visits (o : Outline) (W : List Cut) (I : List Event) (J : List Appointment) : Prop where
  names : ∀ f : Event → Int, bill J (fun a => f a.2) = bill I f
  tally : ∀ q : Price,
    owed o W q ⟨0,o.size⟩ + q 0 (cutOpen o) =
      bill J (amount q) + q (clock o W 1) (.cap false 0 0) + q 0 (.cap true (o.col 2) 0)

structure Cover (o : Outline) (I : List Event) : Prop where
  slots : Slots o
  turns : Turns o
  pos : o.pos 0 = true
  positive : ∀ a ∈ I, a.positive
  visits : ∀ {E W y}, Mesh o E → Measured o E W y → ∃ J, Visits o W I J

def hideCap : Tile → Bool
  | .cap _ _ j => j == 0
  | _ => false

def charge (p : Meter) (q : Price) (t : Int) : Mark → Int
  | .cap op i j =>
      if j = 0 then -p t (!op) (gap i j 0) else q t (.cap op i j)
  | h => q t h

theorem hideCap_correct (p : Meter) (q : Price) (L : List Record) :
    bill L (price p (charge p q)) =
      bill (L.filter fun x => !hideCap x.2) (price p q) := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    rcases m with ⟨t,m⟩
    rw [bill_cons,ih,List.filter_cons]
    cases m with
    | cap op i j =>
      cases op <;> by_cases h : j = 0 <;>
        simp [price,hideCap,cost,charge,Tile.marks,Tile.ports,h] <;> omega
    | _ => simp [price,hideCap,cost,charge,Tile.marks]

variable {I : List Event} {J : List Appointment} {o : Outline} {W : List Cut}

theorem positive_J (g : ∀ a ∈ I, a.positive) (v : Visits o W I J) :
    ∀ a ∈ J, a.2.positive := by
  classical
  intro a mem
  apply Classical.byContradiction
  intro no
  let f (i : Event) : Int := if i.positive then 0 else 1
  have b := v.names f
  have ez : bill I f = 0 := bill_zero (fun i h => if_pos (g i h))
  have t : 0 < bill J (fun a => f a.2) := by
    apply bill_positive mem
    · intro m _
      unfold f
      split <;> omega
    simp [f,no]
  omega

theorem real_charge (p : Meter) (q : Price) (b : ∀ a ∈ J, a.2.positive) :
    bill J (amount (charge p q)) = bill J (amount q) := by
  apply bill_congr
  rintro ⟨t,m⟩ hm
  have hp : m.positive := b _ hm
  cases m with
  | turn op i j =>
    by_cases eq : i = j <;>
      simp [amount,Event.marks,eq,charge,show j ≠ 0 from hp.2]
  | change => rfl

structure Ledger (y : Nat → Nat) (J : List Appointment) (L : List Record) : Prop where
  valid : ∀ a ∈ J, a.2.positive
  inequality : ∀ (p : Meter) (q : Price), Law y p → (∀ t g, 0 ≤ p t true g) →
    bill L (price p q) ≤ bill J (amount q) + p 0 true blank

theorem ledger (g : Cover o I) (a : Accept o 0 o.size 0) :
    ∃ y J L, Ledger y J L ∧ ∀ f : Event → Int, bill J (fun t => f t.2) = bill I f := by
  obtain ⟨E,r⟩ := a
  have m := entire r.region
  obtain ⟨W,y,w⟩ := measure g.slots m
  obtain ⟨J,v⟩ := g.visits m w
  have good := positive_J g.positive v
  obtain ⟨L,h⟩ := r.timed (scene g.slots m w) (incoming w.sub)
  let z : Record := (0,.fork true (o.col o.size) (o.col 2) 0 0 0)
  refine ⟨y,J,z::L.filter (fun x => !hideCap x.2),⟨good,?_⟩,v.names⟩
  intro p q law nonneg
  have b := h p (charge p q) law
  have k := v.tally (charge p q)
  rw [real_charge p q good] at k
  have hb : back o (p 0) (port 0 o.size 0) =
      p 0 false (gap 0 (o.col o.size) 0) := by
    simp [back,Port.use,Port.g,port,bound,g.pos,g.turns.high]
  rw [hideCap_correct,hb] at b
  have eq : price p q z = p 0 true blank +
      (p 0 false (gap 0 (o.col o.size) 0) + p 0 false (gap (o.col 2) 0 0)) +
      q 0 (cutOpen o) := by simp [price,z,cost,Tile.marks,Tile.ports,blank,cutOpen]
  rw [bill_cons,eq]
  change bill _ _ + p 0 false (gap 0 (o.col o.size) 0) ≤ owed o W (charge p q) ⟨0,o.size⟩ at b
  change owed o W (charge p q) ⟨0,o.size⟩ + q 0 (cutOpen o) =
    bill J (amount q) + -p (clock o W 1) true blank + -p 0 false (gap (o.col 2) 0 0) at k
  have ok := nonneg (clock o W 1) blank
  omega

end Morgan.Sweep
