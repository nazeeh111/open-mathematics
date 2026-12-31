import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring

/-! A finite-state binary solver for sparse integer systems.
A row is a list of column indices and signed coefficients. Duplicate
indices contribute repeatedly. All variables are natural numbers.
At each step the low bit of every variable is guessed simultaneously.
The right-hand side uses signed magnitude, including for negative rows. -/
namespace PalletLoading.DigitCarry

abbrev Row (n : ℕ) := List (Fin n × ℤ)
abbrev Sparse (m n : ℕ) := Fin m → Row n
abbrev State (m : ℕ) := Fin m → ℤ
abbrev Bits (n : ℕ) := Fin n → Fin 2
abbrev Input (n : ℕ) := Fin n → ℕ

variable {m n : ℕ}

/-- Signed low digit, with the sign of the integer. -/
def digit (z : ℤ) : ℤ := if z < 0 then -((-z) % 2) else z % 2
/-- Signed quotient obtained by removing the low magnitude bit. -/
def high (z : ℤ) : ℤ := if z < 0 then -((-z) / 2) else z / 2

theorem signedDigit (z : ℤ) :
    z = digit z + 2 * high z ∧ (digit z).natAbs ≤ 1 ∧
    (high z).natAbs = z.natAbs / 2 ∧
    (z ≤ 0 → digit z ≤ 0) ∧ (0 ≤ z → 0 ≤ digit z) := by
  unfold digit high
  split <;> omega

/-- A materialized vector with exactly one value per equation. -/
abbrev Stored (m : ℕ) := { a : Array ℤ // a.size = m }

@[noinline] def store (r : State m) : Stored m := ⟨Array.ofFn r, by simp⟩

def readState (a : Stored m) : State m :=
  fun i => a.val[i.val]'(by rw [a.property]; exact i.isLt)

theorem read_store (r : State m) : readState (store r) = r := by
  funext i
  simp [readState,store]

/-- Caching must occur outside the function taking a row index. -/
def cache (S : Finset (State m)) : Finset (State m) :=
  (S.image store).image readState

theorem cache_eq (S : Finset (State m)) : cache S = S := by
  rw [cache,Finset.image_image]
  simp [Function.comp_def,read_store]

def tailR (r : State m) : State m := fun i => high (r i)

theorem tailR_apply (r : State m) (i : Fin m) : tailR r i = high (r i) := rfl

def rest : ℕ → State m → State m
  | 0, r => r
  | b+1, r => rest b (readState (store (tailR r)))

def Fits (b : ℕ) (r : State m) : Prop := ∀ i, (r i).natAbs < 2^b

theorem rest_eq_zero {b : ℕ} {r : State m} (h : Fits b r) :
    rest b r = (fun _ => 0) := by
  induction b generalizing r with
  | zero =>
    funext i
    change r i = 0
    have hi := h i
    rw [Nat.pow_zero] at hi
    omega
  | succ b ih =>
    rw [rest,read_store]
    apply ih
    intro i
    have hi := h i
    rw [Nat.pow_succ] at hi
    rw [tailR_apply]
    rw [(signedDigit _).2.2.1]
    omega

def dot : Row n → Input n → ℤ
  | [], _ => 0
  | (j,w)::xs, x => w * (x j : ℤ) + dot xs x

def weight : Row n → ℕ
  | [] => 0
  | (_,w)::xs => w.natAbs + weight xs

def values (d : Bits n) : Input n := fun j => (d j).val
def join (d : Bits n) (x : Input n) : Input n := fun j => (d j).val + 2 * x j
def low (x : Input n) : Bits n := fun j => ⟨x j % 2, Nat.mod_lt _ (by decide)⟩
def half (x : Input n) : Input n := fun j => x j / 2

theorem join_low (x : Input n) : join (low x) (half x) = x := by
  funext j
  change x j % 2 + 2 * (x j / 2) = x j
  omega

theorem dot_zero (row : Row n) : dot row (fun _ => 0) = 0 := by
  induction row with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨j,w⟩ := a
    simp [dot,ih]

theorem dot_join (row : Row n) (d : Bits n) (x : Input n) :
    dot row (join d x) = dot row (values d) + 2 * dot row x := by
  induction row with
  | nil => simp [dot]
  | cons a xs ih =>
    obtain ⟨j,w⟩ := a
    rw [dot, dot, dot, ih]
    simp only [join, values, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

theorem dot_digits_le (row : Row n) (d : Bits n) :
    (dot row (values d)).natAbs ≤ weight row := by
  induction row with
  | nil => simp [dot,weight]
  | cons a xs ih =>
    obtain ⟨j,w⟩ := a
    rw [dot,weight]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add _ ih
    have h : (d j).val = 0 ∨ (d j).val = 1 := by omega
    rcases h with h | h <;> simp [values,h]

/-- A legal transition is the exact signed equation before division.
An odd numerator therefore has no successor. -/
def Step (A : Sparse m n) (r c : State m) (d : Bits n) (z : State m) : Prop :=
  ∀ i, c i + dot (A i) (values d) - digit (r i) = 2 * z i

def raw (A : Sparse m n) (r c : State m) (d : Bits n) (i : Fin m) : ℤ :=
  c i + dot (A i) (values d) - digit (r i)

/-- Finite sets implement deduplication at every bit position. -/
def advance (A : Sparse m n) (r : State m) (S : Finset (State m)) : Finset (State m) :=
  S.biUnion fun c =>
    ((Finset.univ : Finset (Bits n)).filter fun d => ∀ i, raw A r c d i % 2 = 0).image
      fun d i => raw A r c d i / 2

theorem mem_advance {A : Sparse m n} {r z : State m} {S : Finset (State m)} :
    z ∈ advance A r S ↔ ∃ c ∈ S, ∃ d : Bits n, Step A r c d z := by
  simp only [advance,Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨c,hc,d,he,rfl⟩
    refine ⟨c,hc,d,?_⟩
    intro i
    have eq := he i
    change raw A r c d i = 2 * (raw A r c d i / 2)
    omega
  · rintro ⟨c,hc,d,hs⟩
    refine ⟨c,hc,d,?_,?_⟩
    · intro i
      have eq : raw A r c d i = 2 * z i := hs i
      omega
    · funext i
      have eq : raw A r c d i = 2 * z i := hs i
      change raw A r c d i / 2 = z i
      omega

def run (A : Sparse m n) : ℕ → State m → Finset (State m) → Finset (State m)
  | 0, _, S => S
  | b+1, r, S => run A b (readState (store (tailR r))) (cache (advance A r S))

def initial (m : ℕ) : Finset (State m) := {fun _ => 0}
def reachable (A : Sparse m n) (r : State m) (b : ℕ) := run A b r (initial m)

def Bounded (A : Sparse m n) (c : State m) : Prop :=
  ∀ i, (c i).natAbs ≤ weight (A i) + 1

theorem step_bounded {A : Sparse m n} {r c z : State m} {d : Bits n}
    (hc : Bounded A c) (hs : Step A r c d z) : Bounded A z := by
  intro i
  have h₁ := hc i
  have h₂ := dot_digits_le (A i) d
  have h₃ := (signedDigit (r i)).2.1
  have h₄ := hs i
  omega

theorem run_bounded {A : Sparse m n} {b : ℕ} {r z : State m}
    {S : Finset (State m)} (h : ∀ c ∈ S, Bounded A c)
    (hz : z ∈ run A b r S) : Bounded A z := by
  induction b generalizing r S with
  | zero => exact h z hz
  | succ b ih =>
    rw [run,read_store,cache_eq] at hz
    apply ih _ hz
    intro c hc
    obtain ⟨v,hv,d,hs⟩ := mem_advance.mp hc
    exact step_bounded (h v hv) hs

theorem reachable_bounded {A : Sparse m n} {b : ℕ} {r z : State m}
    (hz : z ∈ reachable A r b) : Bounded A z := by
  apply run_bounded _ hz
  intro c hc
  simp only [initial,Finset.mem_singleton] at hc
  subst c
  intro i
  simp

/-- Each variable can be written using b unsigned bits, with leading zeros allowed. -/
def Solution (A : Sparse m n) (r : State m) (b : ℕ) : Prop :=
  ∃ x : Input n, (∀ j, x j < 2^b) ∧ ∀ i, dot (A i) x = r i

/-- The remaining signed target is reachable exactly for solutions of the
original system. The initial set S also permits a nonzero incoming carry. -/
theorem run_correct (A : Sparse m n) (b : ℕ) (r : State m) (S : Finset (State m)) :
    rest b r ∈ run A b r S ↔
      ∃ c ∈ S, ∃ x : Input n, (∀ j, x j < 2^b) ∧ ∀ i, c i + dot (A i) x = r i := by
  induction b generalizing r S with
  | zero =>
    rw [rest,run]
    constructor
    · intro hr
      refine ⟨r,hr,fun _ => 0,?_,?_⟩
      · intro j
        exact Nat.two_pow_pos _
      · intro i
        rw [dot_zero,add_zero]
    · rintro ⟨c,hc,x,hx,he⟩
      have z : x = fun _ => 0 := by
        funext j
        have hj := hx j
        rw [Nat.pow_zero] at hj
        omega
      subst x
      have eq : c = r := by
        funext i
        have hi := he i
        rw [dot_zero,add_zero] at hi
        exact hi
      exact eq ▸ hc
  | succ b ih =>
    rw [rest,run,read_store,cache_eq,ih]
    constructor
    · rintro ⟨z,hz,y,hy,he⟩
      obtain ⟨c,hc,d,hs⟩ := mem_advance.mp hz
      refine ⟨c,hc,join d y,?_,?_⟩
      · intro j
        have hj := hy j
        rw [Nat.pow_succ]
        unfold join
        omega
      · intro i
        have h₁ := hs i
        have h₂ := he i
        rw [tailR_apply] at h₂
        have h₃ := (signedDigit (r i)).1
        rw [dot_join]
        omega
    · rintro ⟨c,hc,x,hx,he⟩
      let z : State m := fun i => high (r i) - dot (A i) (half x)
      refine ⟨z,mem_advance.mpr ⟨c,hc,low x,?_⟩,half x,?_,?_⟩
      · intro i
        have hi := he i
        rw [← join_low x,dot_join] at hi
        have hd := (signedDigit (r i)).1
        dsimp only [z]
        omega
      · intro j
        have hj := hx j
        rw [Nat.pow_succ] at hj
        unfold half
        omega
      · intro i
        rw [tailR_apply]
        dsimp only [z]
        omega

theorem reachable_iff (A : Sparse m n) (r : State m) (b : ℕ) :
    rest b r ∈ reachable A r b ↔ Solution A r b := by
  simp only [reachable,initial,run_correct,Finset.mem_singleton,exists_eq_left,zero_add,Solution]

/-- Zero-ending test. Requires Fits b r for correctness. Use solve otherwise. -/
def accept (A : Sparse m n) (r : State m) (b : ℕ) : Bool :=
  decide ((fun _ => 0) ∈ reachable A r b)

/-- Use this version if b is a variable width and the target might have more digits. -/
def solve (A : Sparse m n) (r : State m) (b : ℕ) : Bool :=
  decide (rest b r ∈ reachable A r b)

theorem solve_iff (A : Sparse m n) (r : State m) (b : ℕ) :
    solve A r b = true ↔ Solution A r b := by
  rw [solve,decide_eq_true_eq,reachable_iff]

theorem accept_iff (A : Sparse m n) {r : State m} {b : ℕ} (hr : Fits b r) :
    accept A r b = true ↔ Solution A r b := by
  rw [accept,decide_eq_true_eq,← rest_eq_zero hr,reachable_iff]

/-- Encode one coordinate in a finite alphabet. The modulus is inactive
on every bounded carry. -/
def code (R : ℕ) (c : State m) : Fin m → Fin (2 * R + 3) :=
  fun i => ⟨(c i + (R : ℤ) + 1).toNat % (2 * R + 3), Nat.mod_lt _ (by omega)⟩

theorem decode_code {R : ℕ} {c : State m} (i : Fin m)
    (h : (c i).natAbs ≤ R+1) :
    ((code R c i).val : ℤ) - (R : ℤ) - 1 = c i := by
  have lt : (c i + (R : ℤ) + 1).toNat < 2*R+3 := by omega
  simp only [code,Nat.mod_eq_of_lt lt]
  omega

/-- A uniform row bound gives an explicit bound on the size of every layer. -/
theorem reachable_card (A : Sparse m n) (r : State m) (b R : ℕ)
    (hR : ∀ i, weight (A i) ≤ R) :
    (reachable A r b).card ≤ (2*R+3)^m := by
  let pool : Finset (Fin m → Fin (2*R+3)) := Finset.univ
  have pc : pool.card = (2*R+3)^m := by
    simp [pool,Fintype.card_fun]
  rw [← pc]
  apply Finset.card_le_card_of_injOn (code R) (fun _ _ => Finset.mem_univ _)
  intro c hc z hz eq
  funext i
  have cc := decode_code (R:=R) (c:=c) i
    ((reachable_bounded (A:=A) (r:=r) (b:=b) hc i).trans (Nat.add_le_add_right (hR i) 1))
  have cz := decode_code (R:=R) (c:=z) i
    ((reachable_bounded (A:=A) (r:=r) (b:=b) hz i).trans (Nat.add_le_add_right (hR i) 1))
  rw [eq] at cc
  exact cc.symm.trans cz

theorem choice_card (n : ℕ) : (Finset.univ : Finset (Bits n)).card = 2^n := by
  simp [Bits,Fintype.card_fun]

#print axioms read_store
#print axioms cache_eq
#print axioms signedDigit
#print axioms mem_advance
#print axioms reachable_bounded
#print axioms reachable_card
#print axioms choice_card
#print axioms run_correct
#print axioms accept_iff
#print axioms solve_iff

end PalletLoading.DigitCarry
