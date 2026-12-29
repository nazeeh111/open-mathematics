import PowerInterpolation

/-!
Packed input tests. A proposed list of input columns need not be trusted.
For each allowed input, the first column lies below or at the input,
and whenever a column lies strictly below, the next cannot jump over it.
All adjacent transitions are checked with Boolean operations on naturals.
-/

namespace UniversalInvolutionGroup.PC.Power.Grid

variable {I : Type}

abbrev Column (I : Type) := I → Nat
abbrev Budget := List Nat
def bit (a : Column I) (k : Nat) : I → Bool := fun i => (a i).testBit k

def choose (p a b : Nat) : Nat := b ^^^ (p &&& (a ^^^ b))

theorem choose_bit (p a b k : Nat) :
    (choose p a b).testBit k = if p.testBit k then a.testBit k else b.testBit k := by
  simp only [choose, Nat.testBit_xor, Nat.testBit_and]
  cases p.testBit k <;> cases a.testBit k <;> cases b.testBit k <;> rfl

def slot (q : Budget) (t : Nat) := q[t]?.getD 0

/-- At a given bit position, slot t is set if there is still room for
another t units of weight. -/
def Room (q : Budget) (k d : Nat) : Prop := ∀ t ≤ d, (slot q t).testBit k = true

def spend (q : Budget) (p c : Nat) : Budget :=
  (List.range q.length).map fun t => choose p (slot q (t+c)) (slot q t)

theorem slot_spend (q : Budget) (p c t : Nat) :
    slot (spend q p c) t = choose p (slot q (t+c)) (slot q t) := by
  by_cases h : t < q.length
  · simp [slot, spend, List.getElem?_eq_getElem, h]
  · have h' : q.length ≤ t := by omega
    have h'' : q.length ≤ t+c := by omega
    simp [slot, spend, List.getElem?_eq_none, h', h'', choose]

theorem Room.next {q : Budget} {k d : Nat} (h : Room q k d) (p c : Nat) (b : Bool)
    (e : p.testBit k = b) (hc : (if b then c else 0) ≤ d) :
    Room (spend q p c) k (d - if b then c else 0) := by
  intro t ht
  rw [slot_spend, choose_bit, e]
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] at * <;> apply h <;> omega

/-- The order of significance is the given list order. -/
def Earlier (a b : I → Bool) : List I → Prop
  | [] => False
  | i :: s => (a i = false ∧ b i = true) ∨ (a i = b i ∧ Earlier a b s)

theorem zero_first {a : I → Bool} (b : I → Bool) (s : List I)
    (ha : ∀ i ∈ s, a i = false) : ¬ Earlier b a s := by
  induction s with
  | nil => exact id
  | cons i s ih =>
    rintro (⟨_,h⟩|⟨_,h⟩)
    · simp [ha i List.mem_cons_self] at h
    · exact ih (fun j hj => ha j (List.mem_cons_of_mem _ hj)) h

theorem tie {a b : I → Bool} (s : List I)
    (hab : ¬ Earlier a b s) (hba : ¬ Earlier b a s) :
    ∀ i ∈ s, a i = b i := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have h : a i = b i := by
      cases hi : a i <;> cases hj : b i
      · rfl
      · exact (hab (.inl ⟨hi,hj⟩)).elim
      · exact (hba (.inl ⟨hj,hi⟩)).elim
      · rfl
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hm
    · exact h
    · exact ih (fun h' => hab (.inr ⟨h,h'⟩)) (fun h' => hba (.inr ⟨h.symm,h'⟩)) j hm

/-- A mask can declare a variable unavailable if a prior variable of
the same forbidden block has been set. This predicate only concerns
prefixes still in agreement with the target. -/
def Permit (a free : Column I) (k : Nat) (x : I → Bool) : List I → Prop
  | [] => True
  | i :: s => (x i = true → (free i).testBit k = true) ∧
      (bit a k i = x i → Permit a free k x s)

structure Scan where
  openBits : Nat
  failure : Nat
  used : Nat

def scan (w : I → Nat) (a free : Column I) (q : Budget) : List I → Scan
  | [] => ⟨0, 0, 0⟩
  | i :: s =>
    let rest := scan w a free (spend q (a i) (w i)) s
    let room := (slot q (w i)) &&& (free i)
    let move := room ^^^ (room &&& a i)
    let expected := choose rest.openBits (a i) move
    ⟨rest.openBits ||| move, rest.failure ||| ((a i >>> 1) ^^^ expected),
      a i ||| rest.used⟩

variable {a free : Column I} {s : List I} {i : I} {w : I → Nat}
  {q : Budget} {k d : Nat}

def available (q : Budget) (a free : Column I) (w : I → Nat) (i : I) :=
  let r := slot q (w i) &&& free i
  r ^^^ (r &&& a i)

private theorem step (ok : (scan w a free q (i :: s)).failure.testBit k = false) :
    (scan w a free (spend q (a i) (w i)) s).failure.testBit k = false ∧
    bit a (k+1) i =
      if (scan w a free (spend q (a i) (w i)) s).openBits.testBit k
      then bit a k i else (available q a free w i).testBit k := by
  change ((scan w a free (spend q (a i) (w i)) s).failure |||
      ((a i >>> 1) ^^^ choose (scan w a free (spend q (a i) (w i)) s).openBits
        (a i) (available q a free w i))).testBit k = false at ok
  rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_xor, Nat.testBit_shiftRight,
    Nat.add_comm 1 k, choose_bit] at ok
  have equal {u v : Bool} (e : (u ^^ v) = false) : u = v := by
    cases u <;> cases v <;> simp_all
  exact ⟨ok.1, equal ok.2⟩

private theorem split_available :
    (scan w a free q (i :: s)).openBits.testBit k =
      ((scan w a free (spend q (a i) (w i)) s).openBits.testBit k ||
        (available q a free w i).testBit k) :=
  Nat.testBit_or _ _ _

private theorem at_end (ok : (scan w a free q s).failure.testBit k = false)
    (close : (scan w a free q s).openBits.testBit k = false) :
    ∀ j ∈ s, bit a (k+1) j = false := by
  induction s generalizing q with
  | nil => simp
  | cons i s ih =>
    rw [split_available, Bool.or_eq_false_iff] at close
    obtain ⟨oks, eq⟩ := step ok
    intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · simpa [close.1, close.2] using eq
    · exact ih oks close.1 j mem

private theorem no_jump {x : I → Bool}
    (ok : (scan w a free q s).failure.testBit k = false)
    (budget : Room q k d) (permit : Permit a free k x s)
    (cost : charge w x s ≤ d) (lt : Earlier (bit a k) x s) :
    (scan w a free q s).openBits.testBit k = true ∧ ¬Earlier x (bit a (k+1)) s := by
  induction s generalizing q d with
  | nil => exact False.elim lt
  | cons i s ih =>
    obtain ⟨oks, eq⟩ := step ok
    rw [split_available]
    rw [charge] at cost
    rcases lt with ⟨h0, h1⟩ | ⟨ha, hlt⟩
    · rw [h1, if_pos rfl] at cost
      have fav : (available q a free w i).testBit k = true := by
        change (a i).testBit k = false at h0
        simp [available, Nat.testBit_xor, Nat.testBit_and,
          budget (w i) (by omega), permit.1 h1, h0]
      refine ⟨by simp [fav], ?_⟩
      intro bad
      rcases bad with ⟨h,_⟩ | ⟨he, b⟩
      · simp [h1] at h
      · by_cases oc : (scan w a free (spend q (a i) (w i)) s).openBits.testBit k = true
        · simp [eq, h1, h0, oc] at he
        · exact zero_first _ _ (at_end oks (Bool.eq_false_iff.mpr oc)) b
    · obtain ⟨op, ge⟩ := ih oks
        (budget.next (a i) (w i) (x i) ha (by omega)) (permit.2 ha) (by omega) hlt
      refine ⟨by simp [op], ?_⟩
      have h : bit a (k+1) i = x i := eq.trans (by rw [if_pos op]; exact ha)
      rintro (⟨h1,h2⟩ | ⟨_,b⟩)
      · simp [h, h1] at h2
      · exact ge b

def initial (n d : Nat) : Budget := List.replicate (d + 1) (2^n - 1)

theorem initial_room (d : Nat) {n k : Nat} (hk : k < n) : Room (initial n d) k d := by
  intro t ht
  simp [initial, slot, List.getElem?_replicate, Nat.lt_succ_of_le ht,
    Nat.testBit_two_pow_sub_one, hk]

private theorem first_empty
    (h : (scan w a free q s).used.testBit 0 = false) :
    ∀ j ∈ s, bit a 0 j = false := by
  induction s generalizing q with
  | nil => simp
  | cons i s ih =>
    simp only [scan, Nat.testBit_or, Bool.or_eq_false_iff] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hm
    · exact h.1
    · exact ih h.2 j hm

def checks (w : I → Nat) (a free : Column I) (n d : Nat) (s : List I) : Bool :=
  let state := scan w a free (initial n d) s
  n > 0 && state.failure == 0 && !state.used.testBit 0 && !state.openBits.testBit (n - 1)

/-- Every eligible sparse assignment occurs, even for supplied rather
than recursively computed columns. -/
theorem coverage {n : Nat} (all : ∀ i, i ∈ s)
    (checked : checks w a free n d s = true)
    (x : I → Bool) (permit : ∀ k < n, Permit a free k x s) (cost : charge w x s ≤ d) :
    ∃ k < n, bit a k = x := by
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true'] at checked
  obtain ⟨⟨⟨hn,ok⟩,empty⟩,last⟩ := checked
  have aux (fuel k : Nat) (hk : k < n) (h : n ≤ k + fuel)
      (ge : ¬ Earlier x (bit a k) s) : ∃ j < n, bit a j = x := by
    induction fuel generalizing k with
    | zero => omega
    | succ fuel ih =>
      by_cases lt : Earlier (bit a k) x s
      · have fine : (scan w a free (initial n d) s).failure.testBit k = false := by
          rw [ok]; simp
        obtain ⟨op,ge'⟩ := no_jump fine (initial_room d hk) (permit k hk) cost lt
        have ne : k ≠ n - 1 := by
          intro e
          rw [e, last] at op
          contradiction
        exact ih (k+1) (by omega) (by omega) ge'
      · exact ⟨k, hk, funext (fun i => tie s lt ge i (all i))⟩
  exact aux n 0 hn (by omega) (zero_first _ _ (first_empty empty))

#print axioms coverage

end UniversalInvolutionGroup.PC.Power.Grid
