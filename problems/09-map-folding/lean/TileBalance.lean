import EventLedger

namespace Morgan.Sweep
variable {J : List Appointment} {L : List Record} {y : Nat → Nat}

def payEvent (f : Event → Int) (_ : Int) : Mark → Int
  | .fork op i j => f (.turn op i j)
  | .pulse false d a b => f (.change d a b)
  | _ => 0

def dues (f : Appointment → Int) (t : Int) : Mark → Int
  | .fork op i j => if i = j then 0 else f (t,.turn op i j)
  | .cap op i j => -f (t,.turn op i j)
  | .pulse false d a b => f (t,.change d a b)
  | .pulse true d a b => -f (t,.change d a b)

def toll (f : Appointment → Int) (r : Record) : Int := bill r.2.marks (dues f r.1)

def priceZero : Meter := fun _ _ _ => 0

def Paired (L : List Record) := ∀ f, bill L (toll f) = 0

def Proper (y : Nat → Nat) (r : Record) :=
  match r.2 with
  | .through _ a _ b _ => y a < y b
  | _ => True

theorem no_charge (f : Appointment → Int) (a : Appointment) : amount (dues f) a = 0 := by
  rcases a with ⟨t,(_|_)⟩ <;> simp [amount,Event.marks,dues] <;>
    (try split) <;> (try simp [dues]) <;> omega

theorem ticket (f : Event → Int) (a : Appointment) : amount (payEvent f) a = f a.2 := by
  rcases a with ⟨t,(_|_)⟩ <;> simp [amount,Event.marks,payEvent]
  split <;> simp [payEvent]

theorem Ledger.paired (h : Ledger y J L) : Paired L := by
  have aux (f : Appointment → Int) : bill L (toll f) ≤ 0 := by
    have v := h.inequality priceZero (dues f) (fun _ => fun _ => by exact Int.le_refl _)
      (fun _ _ => Int.le_refl _)
    have a := bill_zero (L := J) (f := amount (dues f)) (fun a _ => no_charge f a)
    rw [a,Int.zero_add] at v
    have eq : bill L (price priceZero (dues f)) = bill L (toll f) := by
      apply bill_congr
      intro r _
      unfold price cost toll
      rw [bill_zero (f := priceZero _ true) (by intros; rfl),
          bill_zero (f := priceZero _ false) (by intros; rfl),Int.zero_add,Int.zero_add]
    rw [eq] at v
    exact v
  intro f
  have eq : bill L (toll (fun a => -f a)) = -bill L (toll f) := by
    rw [← bill_neg]
    apply bill_congr
    intro r _
    unfold toll
    rw [← bill_neg]
    apply bill_congr
    intro m _
    cases m with
    | cap => rfl
    | fork => simp [dues]; split <;> omega
    | pulse b _ _ _ => cases b <;> rfl
  have a := aux f
  have b := aux (fun a => -f a)
  omega

open Classical in
noncomputable def fault (y : Nat → Nat) : Meter := fun _ use g =>
  if use = true ∧ ¬Ordered y g then 1 else 0

def invalid (_ : Int) : Mark → Int
  | .pulse _ _ a _ => if a = 0 then 1 else 0
  | _ => 0

theorem fault_nonneg (y : Nat → Nat) (r : Record) : 0 ≤ price (fault y) invalid r := by
  unfold price cost
  apply Int.add_nonneg
  · apply Int.add_nonneg <;> apply bill_nonneg <;> intro a _ <;> unfold fault <;> split <;> omega
  apply bill_nonneg
  intro a _
  cases a <;> simp [invalid] <;> split <;> omega

theorem Ledger.proper (h : Ledger y J L) : ∀ r ∈ L, Proper y r := by
  have law : Law y (fault y) := by
    intro g hg t u _
    simp [fault,hg]
  have bad := h.inequality _ invalid law (by intro t g; unfold fault; split <;> omega)
  have zero : bill J (amount invalid) = 0 := by
    apply bill_zero
    rintro ⟨t,a⟩ m
    have hp : a.positive := h.valid _ m
    cases a with
    | change d i j => simp [amount,Event.marks,invalid,show i ≠ 0 from hp.1]
    | turn => unfold amount; dsimp [Event.marks]; split <;> simp [invalid]
  have unit : Ordered y blank := by simp [Ordered,blank,gap]
  rw [zero] at bad
  simp only [fault,unit,not_true_eq_false,and_false,if_false,Int.zero_add] at bad
  intro r m
  have low : price (fault y) invalid r ≤ 0 := by
    apply Int.le_of_not_gt
    intro high
    exact (Int.not_lt.mpr bad) (bill_positive m (fun a _ => fault_nonneg y a) high)
  rcases r with ⟨t,r⟩
  cases r with
  | through d a a' b b' =>
    change y a < y b
    have ok : Ordered y (gap a b 0) := by
      apply Classical.byContradiction
      intro no
      simp [price,cost,Tile.marks,Tile.ports,invalid,fault,no] at low
      split at low <;> split at low <;> omega
    simp [price,cost,Tile.marks,Tile.ports,invalid,fault,ok] at low
    apply ok <;> dsimp [gap] <;> split at low <;> split at low <;> omega
  | _ => trivial

#print axioms Ledger.proper
end Morgan.Sweep
