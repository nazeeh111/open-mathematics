import Tables

/-!
Six labelled ports. An offer is one of 15 matchings together with
path parities of odd total. Use the matching with the smaller member
of each pair first, and increasing first members. The matching index
is lexicographic from zero. The two low bits are the parities at the
first two pairs, in that order. The third parity is forced.

The interface uses these offer codes directly. The dictionary of
initial masks and the two reindexing maps are in Tables.lean.
All implications below are checked without trusting the successor or
witness columns of that dictionary.
-/

namespace Six

abbrev Profile := Nat → Prop

def bit (s i : Nat) : Bool := ((mask s >>> i) &&& 1) == 1

def Covers (p : Profile) (s : Nat) : Prop :=
  ∀ i, i < 60 → bit s i = true → p i

def Core (p : Profile) : Prop := ∃ k, k < 16 ∧ Covers p k
def Good (p : Profile) : Prop := ∃ s, s < 91 ∧ Covers p s

/-- Pullback of the guaranteed offers when ports 0 and 1 are joined.
The first three matchings pair them together, in which case an even
path is required. Otherwise these two labels occur in the first two
pairs and both parities change. Either order may be used. -/
def Joined (s i : Nat) : Bool :=
  if i < 12 then (i % 2 == 0) && bit s i
  else bit s (i ^^^ 3) || bit s (swap (i ^^^ 3))

def Move (p q : Profile) : Prop :=
  (∀ i, i < 60 → p (shift i) → q i) ∨
  (∀ i, i < 60 → p (swap i) → q i) ∨
  ((∀ i, i < 12 → i % 2 = 0 → p i → q i) ∧
   (∀ i, 12 ≤ i → i < 60 → p (i ^^^ 3) ∨ p (swap (i ^^^ 3)) → q i))

-- There is no assumption that a profile contains only the indicated offers.
inductive Built : Profile → Prop where
  | start {p} : Core p → Built p
  | step {p q} : Built p → Move p q → Built q

private def check (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && check f n

private theorem each {f : Nat → Bool} {n : Nat} (h : check f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp h
    exact fun i hi => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
      (fun e => e.symm ▸ both.1) (fun lt => ih both.2 i lt)

private def valid (next : Nat) (can : Nat → Bool) : Bool :=
  decide (next < 91) && check (fun i => !(bit next i) || can i) 60

private def common (k s : Nat) : Bool :=
  let i := witness (91 * k + s)
  decide (i < 60) && (bit k i && bit s i)

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private theorem ranges : check (fun i =>
    decide (shift i < 60) && (decide (swap i < 60) &&
    (decide ((i ^^^ 3) < 60) && decide (swap (i ^^^ 3) < 60)))) 60 = true := by
  decide +kernel

private theorem turns : check (fun s =>
    valid (turn s) (fun i => bit s (shift i))) 91 = true := by decide +kernel

private theorem exchanges : check (fun s =>
    valid (exchange s) (fun i => bit s (swap i))) 91 = true := by decide +kernel

private theorem extensions : check (fun s =>
    valid (successor s) (Joined s)) 91 = true := by decide +kernel

private theorem meetings : check (fun k => check (common k) 91) 16 = true := by
  decide +kernel

private theorem transfer {s : Nat} {f : Nat → Bool} {q : Profile}
    (v : valid s f = true) (applyRule : ∀ i, i < 60 → f i = true → q i) :
    Good q := by
  obtain ⟨bound, validRow⟩ := Bool.and_eq_true_iff.mp v
  refine ⟨s, of_decide_eq_true bound, ?_⟩
  intro i hi used
  have h := each validRow i hi
  apply applyRule i hi
  simpa only [used, Bool.not_true, Bool.false_or] using h

theorem preserve {p q : Profile} (ok : Good p) (m : Move p q) : Good q := by
  obtain ⟨s, hs, has⟩ := ok
  rcases m with rot | perm | add
  · refine transfer (each turns s hs) ?_
    intro i hi h
    have r := Bool.and_eq_true_iff.mp (each ranges i hi)
    exact rot i hi (has _ (of_decide_eq_true r.1) h)
  · refine transfer (each exchanges s hs) ?_
    intro i hi h
    have r := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (each ranges i hi)).2
    exact perm i hi (has _ (of_decide_eq_true r.1) h)
  · refine transfer (each extensions s hs) ?_
    intro i hi h
    by_cases cap : i < 12
    · rw [Joined, ite_eq_left cap] at h
      have r := Bool.and_eq_true_iff.mp h
      exact add.1 i cap (eq_of_beq r.1) (has _ hi r.2)
    · rw [Joined, ite_eq_right cap] at h
      have u := (Bool.and_eq_true_iff.mp (each ranges i hi)).2
      have r := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp u).2
      refine add.2 i (Nat.le_of_not_lt cap) hi ?_
      exact (Bool.or_eq_true_iff.mp h).elim
        (fun a => .inl (has _ (of_decide_eq_true r.1) a))
        (fun a => .inr (has _ (of_decide_eq_true r.2) a))

theorem validSequence {p : Profile} (d : Built p) : Good p := by
  induction d with
  | start h =>
    obtain ⟨k, hk, covers⟩ := h
    exact ⟨k, Nat.lt_trans hk (by decide), covers⟩
  | step _ m ih => exact preserve ih m

/-- A coherent core and any number of reindexings and extensions of
a coherent core necessarily have an identical offer. -/
theorem close {p q : Profile} (l : Core p) (r : Built q) :
    ∃ i, i < 60 ∧ p i ∧ q i := by
  obtain ⟨k, hk, left⟩ := l
  obtain ⟨s, hs, right⟩ := validSequence r
  have e := each (each meetings k hk) s hs
  have hit := Bool.and_eq_true_iff.mp e
  have hi := of_decide_eq_true hit.1
  have both := Bool.and_eq_true_iff.mp hit.2
  exact ⟨_, hi, left _ hi both.1, right _ hi both.2⟩

end Six
