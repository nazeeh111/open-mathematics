import PowerBranch
import PowerFirst

/-!
The last certificate represents each coordinate of the commutator
square as a sum of products. Each summand has a factor vanishing on
one argument. Equality is checked at total weighted degree ten.
-/

namespace UniversalInvolutionGroup.PC.Power.Ideal

open Grid Batch

set_option exponentiation.threshold 512

structure Term where
  flip : Bool
  number : Nat
  factor : Mon

abbrev Equation := List Term

def project {α : Type} (x : Two → α) (flip : Bool) : Index → α :=
  if flip then fun i => x (.inr i) else fun i => x (.inl i)

def term (x : Two → Bool) (r : Basis) (u : Term) : Bool :=
  row (project x u.flip) (r u.number) && mono (project x (!u.flip)) u.factor

def combination (x : Two → Bool) (r : Basis) : Equation → Bool
  | [] => false
  | u :: s => term x r u ^^ combination x r s

def entry (a : Two → Nat) (r : Basis) (u : Term) : Nat :=
  times (project a (!u.flip)) u.factor (packed (project a u.flip) (r u.number))

def batch (a : Two → Nat) (r : Basis) : Equation → Nat
  | [] => 0
  | u :: s => entry a r u ^^^ batch a r s

def fits (r : Basis) (u : Term) : Bool :=
  degree (r u.number) + deg u.factor ≤ 10

def ready (a : Two → Nat) (ans : Cols) (r : Basis) (i : Index) (s : Equation) : Bool :=
  s.all (fits r) && batch a r s == ans i

theorem project_bit (a : Two → Nat) (b : Bool) (k : Nat) :
    bit (project a b) k = project (bit a k) b := by
  cases b <;> rfl

variable {r : Basis} {A : Type} (C : Coordinates table A)

theorem packed_combination (a : Two → Nat) (hr : ValidBase r) (s : Equation) (k : Nat) :
    (batch a r s).testBit k = combination (bit a k) r s := by
  induction s with
  | nil => simp [batch,combination]
  | cons u s ih =>
    rw [batch, Nat.testBit_xor, entry, times_bit, packed_bit _ _ _ (valid_parts (hr _)).2,
      project_bit,project_bit,ih,combination,term,Bool.and_comm]

theorem project_degree {f : Vector → Bool} {d : Nat} (b : Bool)
    (h : Form table.weight d f) :
    Form pairWeight d (fun x => f (project x b)) := by
  have hv (i : Index) : Form pairWeight (table.weight i) (fun x => project x b i) := by
    cases b
    · exact .var (Sum.inl i)
    · exact .var (Sum.inr i)
  induction h with
  | zero => exact .zero _
  | one => exact .one
  | var i => exact hv i
  | xor _ _ a c => exact .xor a c
  | prod _ _ a c => exact .prod a c
  | lift _ le a => exact .lift a le

theorem combination_degree (s : Equation) (ok : s.all (fits r) = true) :
    Form pairWeight 10 (fun x => combination x r s) := by
  induction s with
  | nil => exact .zero _
  | cons u s ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨h,ht⟩ := ok
    have he : degree (r u.number) + deg u.factor ≤ 10 := of_decide_eq_true h
    exact .xor (.lift (.prod (project_degree u.flip (row_degree _))
      (project_degree (!u.flip) (mono_degree u.factor))) he) (ih ht)

theorem combination_zero (hz : ∀ i, Vanishes C (r i)) (s : Equation) (x : Two → Bool)
    (root : ∀ b, IsRoot C (project x b)) :
    combination x r s = false := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    have he := hz u.number _ (first_sparse C _ (root u.flip)) (root u.flip)
    simp only [combination,term, he, Bool.false_and, ih, Bool.xor_false]

structure BinaryData where
  a : Two → Nat
  ans : Cols
  spans : ∀ x, Compatible pairBan x → charge pairWeight x pairLetters ≤ 10 →
    ∃ k, bit a k = x
  result : ∀ {A : Type} (C : Coordinates table A) (k : Nat) (i : Index),
    pairBit C i (both (bit a k)) = bit ans k i

theorem ready_sound (B : BinaryData) (hr : ValidBase r) (hz : ∀ i, Vanishes C (r i))
    {s : Equation} {i : Index} (ok : ready B.a B.ans r i s = true)
    (x : Two → Bool) (root : ∀ b, IsRoot C (project x b)) :
    pairBit C i (both x) = false := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq] at ok
  have bothok : Compatible pairBan x := (pair_compat x).mpr
    ⟨first_sparse C _ (root false),first_sparse C _ (root true)⟩
  have check (z) (hz : Compatible pairBan z) (wz : charge pairWeight z pairLetters ≤ 10) :
      pairBit C i (both z) = combination z r s := by
    obtain ⟨k,rfl⟩ := B.spans _ hz wz
    rw [B.result, ← packed_combination _ hr]
    exact congrArg (fun v : Nat => v.testBit k) ok.2.symm
  have e := sparse_interpolation (P := Compatible pairBan)
    (fun _ y h => h.down y) pairLetters nd_pairLetters
    (.lift (pair_form C i) (table_bounds i).2.1) (combination_degree s ok.1)
    check x bothok
  exact e.trans (combination_zero C hz s x root)

def bitsOf (u : A) : Vector := fun i => atBit i (C.encode u).val

theorem bits_root {u : A} (hu : square C.G.mul u = C.G.one) :
    IsRoot C (bitsOf C u) := by
  intro i
  unfold squareOf sqBit bitsOf
  rw [repr_bits, hu, encode_one]
  simp [atBit]

theorem all_pairs (B : BinaryData) (hr : ValidBase r)
    (hz : ∀ {A : Type} (C : Coordinates table A) i, Vanishes C (r i))
    (verified : ∀ i, ∃ s, ready B.a B.ans r i s = true) : Admissible table := by
  intro A C u v hu hv
  let x := Sum.elim (bitsOf C u) (bitsOf C v)
  have root : ∀ b, IsRoot C (project x b) := by
    intro b
    cases b
    · exact bits_root C hu
    · exact bits_root C hv
  rw [C.G.fourth_product_eq_comm_square hu hv, ← encode_zero_iff]
  intro i
  obtain ⟨s, ok⟩ := verified i
  have eq := ready_sound C B hr (hz C) ok x root
  simp only [pairBit, both, x, Sum.elim_inl, Sum.elim_inr, bitsOf, repr_bits] at eq
  exact eq

#print axioms all_pairs

end UniversalInvolutionGroup.PC.Power.Ideal
