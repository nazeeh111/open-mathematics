import Lean

namespace SpareTransfers

/-- A window lists the four edges in path or cyclic order. -/
structure Window (E : Type u) where
  a : E
  b : E
  c : E
  d : E

def Valid (inc : E → E → Prop) (window : Window E → Prop) (color : E → C) : Prop :=
  (∀ a b, inc a b → color a ≠ color b) ∧
  (∀ w, window w → color w.a = color w.c → color w.b ≠ color w.d)

def transfer (color : E → C) (chosen : E → Bool) (blank : C) (e : E) : C :=
  if chosen e then blank else color e

/-- Any equality created at a checked pair already held before the transfer. -/
theorem equality_reflects (color : E → C) (chosen : E → Bool) (source blank : C)
    (source_only : ∀ e, chosen e = true → color e = source)
    {a b : E} (hab : chosen a = true → color b ≠ blank)
    (hba : chosen b = true → color a ≠ blank)
    (h : transfer color chosen blank a = transfer color chosen blank b) :
    color a = color b := by
  cases ha : chosen a <;> cases hb : chosen b
  · simpa [transfer, ha, hb] using h
  · exact False.elim (hba hb (by simpa [transfer, ha, hb] using h))
  · exact False.elim (hab ha (by simpa [transfer, ha, hb] using h.symm))
  · exact (source_only a ha).trans (source_only b hb).symm

/-- Adjacency or a two-step chain in the line graph of named edges. -/
def Near (inc : E → E → Prop) (a b : E) : Prop :=
  inc a b ∨ ∃ m, inc a m ∧ inc m b

theorem transfer_valid (inc : E → E → Prop) (window : Window E → Prop)
    (symm : ∀ a b, inc a b → inc b a)
    (chain : ∀ w, window w → inc w.a w.b ∧ inc w.b w.c ∧ inc w.c w.d)
    (color : E → C) (chosen : E → Bool) (source blank : C)
    (source_only : ∀ e, chosen e = true → color e = source)
    (absent : ∀ a b, chosen a = true → Near inc a b → color b ≠ blank)
    (valid : Valid inc window color) :
    Valid inc window (transfer color chosen blank) := by
  have rev : ∀ a b, Near inc a b → Near inc b a := by
    intro a b h
    rcases h with h | ⟨m, h₁, h₂⟩
    · exact Or.inl (symm _ _ h)
    · exact Or.inr ⟨m, symm _ _ h₂, symm _ _ h₁⟩
  have reflects : ∀ a b, Near inc a b →
      transfer color chosen blank a = transfer color chosen blank b → color a = color b := by
    intro a b h
    exact equality_reflects color chosen source blank source_only
      (fun h' => absent a b h' h) (fun h' => absent b a h' (rev a b h))
  constructor
  · intro a b h eq
    exact valid.1 a b h (reflects a b (Or.inl h) eq)
  · intro w hw ac bd
    obtain ⟨h₁,h₂,h₃⟩ := chain w hw
    exact valid.2 w hw (reflects _ _ (Or.inr ⟨w.b,h₁,h₂⟩) ac)
      (reflects _ _ (Or.inr ⟨w.c,h₂,h₃⟩) bd)

/-- The two marks name the incident colors; blank is absent on the current patch. -/
structure Port where
  blank : Nat
  first : Nat
  second : Nat
deriving DecidableEq, Repr

def Port.good (s : Port) : Bool :=
  s.blank == 0 && s.first >= 3 && s.second >= 3

def Port.apply (s : Port) (x : Nat) : Port :=
  ⟨x, if s.first == x then s.blank else s.first,
      if s.second == x then s.blank else s.second⟩

/-- Pick a class to transfer into the blank; the class's previous name becomes blank. -/
def Port.pick (s : Port) : Nat :=
  if s.first >= 3 && s.second >= 3 then 0
  else if s.blank >= 3 then (if s.first < 3 then s.first else s.second)
  else if s.first != 3 && s.second != 3 then 3
  else if s.first != 4 && s.second != 4 then 4 else 5

def Port.plan (s : Port) (budget : Nat) : List Nat :=
  match budget with
  | 0 => []
  | n+1 => if s.good then [] else s.pick :: (s.apply s.pick).plan n

/-- Check every transfer names a real, nonblank class and ends at the normalized target. -/
def Port.reaches (s : Port) : List Nat → Bool
  | [] => s.good
  | x::xs => x < 6 && x != s.blank && (s.apply x).reaches xs

theorem plan_length (s : Port) (n : Nat) : (s.plan n).length ≤ n := by
  induction n generalizing s with
  | zero => simp [Port.plan]
  | succ n ih =>
    simp only [Port.plan]
    split
    · simp
    · simpa using Nat.succ_le_succ (ih (s.apply s.pick))

/-- Normalize the desired pendant to 0 and the two forbidden flank names to 1,2. -/
theorem five_transfers (b u v : Fin 6) :
    b ≠ u → b ≠ v → u ≠ v →
    let s : Port := ⟨b.val,u.val,v.val⟩
    ∃ moves : List Nat, moves.length ≤ 5 ∧ s.reaches moves = true := by
  have table : ∀ (bb uu vv : Fin 6), bb ≠ uu → bb ≠ vv → uu ≠ vv →
      let s : Port := ⟨bb.val,uu.val,vv.val⟩
      s.reaches (s.plan 5) = true := by decide +kernel
  intro h₁ h₂ h₃
  exact ⟨_,plan_length _ _,table b u v h₁ h₂ h₃⟩

def Port.possible (s : Port) : Nat → Bool
  | 0 => s.good
  | n+1 => s.good || (List.range 6).any fun x => x != s.blank && (s.apply x).possible n

theorem possible_of_reaches (s : Port) (xs : List Nat) (n : Nat)
    (hl : xs.length ≤ n) (h : s.reaches xs = true) : s.possible n = true := by
  induction n generalizing xs s with
  | zero =>
    cases xs with
    | nil => exact h
    | cons x xs => simp at hl
  | succ n ih =>
    cases xs with
    | nil => simp [Port.possible, Port.reaches] at h ⊢; exact Or.inl h
    | cons x xs =>
      have hr := (Bool.and_eq_true _ _).mp h
      have hx := (Bool.and_eq_true _ _).mp hr.1
      apply (Bool.or_eq_true _ _).mpr
      apply Or.inr
      apply List.any_eq_true.mpr
      refine ⟨x,List.mem_range.mpr (of_decide_eq_true hx.1),?_⟩
      exact (Bool.and_eq_true _ _).mpr ⟨hx.2,ih _ _ (by simpa using hl) hr.2⟩

theorem four_can_fail :
    ¬ ∃ xs : List Nat, xs.length ≤ 4 ∧ (Port.mk 0 1 2).reaches xs = true := by
  have checked : (Port.mk 0 1 2).possible 4 = false := by decide +kernel
  rintro ⟨xs,hl,h⟩
  have hp := possible_of_reaches _ xs 4 hl h
  simp [checked] at hp


/-- One port in a three-port certificate: its two original flank labels and transfers. -/
abbrev Row := Nat × Nat × List Nat

def insertionCases : List (List Row) :=
  [[(0,1,[]), (0,1,[2]), (0,1,[3])],
   [(0,1,[]), (0,1,[3]), (0,2,[4])],
   [(0,1,[]), (0,1,[4]), (2,3,[0,2])],
   [(0,1,[1]), (0,2,[2]), (0,3,[3])],
   [(0,1,[]), (0,2,[3]), (1,2,[4])],
   [(0,1,[4]), (0,2,[2]), (1,3,[3])],
   [(0,1,[1]), (0,2,[2]), (3,4,[3])]]

def Row.run (r : Row) : Option Port := Id.run do
  let mut state : Port := ⟨5,r.1,r.2.1⟩
  for x in r.2.2 do
    if x >= 6 || x == state.blank then return none
    state := state.apply x
  return some state

def insertionValid (rs : List Row) : Bool :=
  let final := rs.filterMap Row.run
  let blanks := final.map Port.blank
  final.length == 3 && decide blanks.Nodup &&
    final.all (fun s => !(blanks.contains s.first || blanks.contains s.second)) &&
    rs.all (fun r => r.2.2.length <= 2) &&
    (rs.filter fun r => r.2.2.length == 2).length <= 1 &&
    ((rs.any fun r => r.2.2.length == 2) == false || rs.any fun r => r.2.2.isEmpty)

theorem insertion_certificates : insertionCases.all insertionValid = true := by decide +kernel

end SpareTransfers

#print axioms SpareTransfers.transfer_valid
#print axioms SpareTransfers.five_transfers
#print axioms SpareTransfers.four_can_fail

#print axioms SpareTransfers.insertion_certificates
