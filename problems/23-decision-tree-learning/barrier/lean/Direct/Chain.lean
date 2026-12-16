import Direct.Clauses
import Mathlib.Data.Fintype.BigOperators

/-!
Compile a general CNF of L literal occurrences to L + 2 triples on
2L + 1 bits. A single zero sentinel handles both ends of every chain.
The compiler only uses the input literals and an indexing convention.
-/

namespace Direct.Chain

open Finset

/-- Original variables are numbered in a space of size L. Numbering
by first occurrence and leaving unused names is enough. No bound on
the number of empty clauses is needed. -/
structure Formula (L : ℕ) where
  clauses : ℕ
  width : Fin clauses → ℕ
  literal : (i : Fin clauses) → Fin (width i) → Lit (Fin L)
  length : ∑ i, width i = L

variable {L : ℕ} (F : Formula L)

-- Keep the statement local. Forcing an imported lazy equation lemma
-- here and in another branch would duplicate its name during replay.
private theorem sat_triple {V : Type} (c : Clause V) (x : V → Bit) :
    Sat c x ↔ x c.1.1 = c.1.2 ∨ x c.2.1.1 = c.2.1.2 ∨ x c.2.2.1 = c.2.2.2 :=
  Iff.rfl

abbrev Occ := (i : Fin F.clauses) × Fin (F.width i)
abbrev Wires := Fin L ⊕ (Occ F ⊕ Unit)
abbrev Rows := Bool ⊕ Occ F

structure Numbering where
  wire : Wires F ≃ Fin (2*L+1)
  row : Rows F ≃ Fin (L+2)

theorem positions : Fintype.card (Occ F) = L := by
  simp only [Occ, Fintype.card_sigma, Fintype.card_fin]
  exact F.length

theorem numbering : Nonempty (Numbering F) := by
  have wires : Fintype.card (Wires F) = 2*L+1 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, positions,
      Fintype.card_unit]
    omega
  have rows : Fintype.card (Rows F) = L+2 := by
    rw [Fintype.card_sum, Fintype.card_bool, positions, Nat.add_comm]
  exact ⟨⟨Fintype.equivFinOfCardEq wires, Fintype.equivFinOfCardEq rows⟩⟩

def Holds (x : Fin L → Bit) : Prop :=
  ∀ i, ∃ j, x (F.literal i j).1 = (F.literal i j).2

def original (w : Wires F → Bit) (i : Fin L) : Bit := w (.inl i)
def zero : Wires F := .inr (.inr ())
def node (i : Fin F.clauses) (j : ℕ) : Wires F :=
  if h : j < F.width i then .inr (.inl ⟨i,⟨j,h⟩⟩) else zero F

/-- The second sentinel clause forces a conflict iff an empty
clause occurs. In a nonempty clause the first link requests a true
literal or the next link. Later links are guarded by the current bit. -/
def triple : Rows F → Clause (Wires F)
  | .inl b =>
    let v : Bit := if b = true ∧ ∃ i, F.width i = 0 then 1 else 0
    let ℓ := (zero F, v)
    (ℓ, ℓ, ℓ)
  | .inr ⟨i,j⟩ =>
    let a := F.literal i j
    let guard : Lit (Wires F) :=
      if j.val = 0 then (zero F, 1) else (node F i j.val, 0)
    (guard, (.inl a.1, a.2), (node F i (j.val+1), 1))

abbrev Prefix (x : Fin L → Bit) (i : Fin F.clauses) (j : ℕ) : Prop :=
  ∀ t : Fin (F.width i), t.val < j → x (F.literal i t).1 ≠ (F.literal i t).2

/-- Extend the original assignment by activating precisely the
links whose preceding literals all failed. -/
def extend (x : Fin L → Bit) : Wires F → Bit
  | .inl i => x i
  | .inr (.inr _) => 0
  | .inr (.inl ⟨i,j⟩) =>
    if ∀ t : Fin (F.width i), t.val < j.val → x (F.literal i t).1 ≠ (F.literal i t).2
      then 1 else 0

theorem extend_node (x : Fin L → Bit) {i : Fin F.clauses} {j : ℕ}
    (h : j < F.width i) :
    extend F x (node F i j) = if Prefix F x i j then 1 else 0 := by
  classical
  simp [node, h, extend, Prefix]

theorem forward (x : Fin L → Bit) (ok : Holds F x) :
    ∀ a, Sat (triple F a) (extend F x) := by
  have all : ¬ ∃ i, F.width i = 0 := by
    rintro ⟨i,hi⟩
    obtain ⟨j,_⟩ := ok i
    have := j.isLt
    omega
  rintro (b|⟨i,j⟩)
  · simp [sat_triple, triple, all, zero, extend]
  simp only [triple, sat_triple]
  by_cases yes : x (F.literal i j).1 = (F.literal i j).2
  · exact Or.inr (Or.inl yes)
  by_cases pre : Prefix F x i j.val
  · right; right
    have pre' : Prefix F x i (j.val+1) := by
      intro u hu
      by_cases e : u = j
      · exact e ▸ yes
      exact pre u (by have ne : u.val ≠ j.val := (Fin.ne_iff_vne u j).mp e; omega)
    obtain ⟨v,hv⟩ := ok i
    have more : j.val+1 < F.width i := by
      have bound : j.val+1 ≤ v.val := Nat.le_of_not_gt (fun h => pre' v h hv)
      exact lt_of_le_of_lt bound v.isLt
    rw [extend_node F x more, if_pos pre']
  have nz : j.val ≠ 0 := by
    intro z
    apply pre
    intro u hu
    omega
  left
  simp only [if_neg nz]
  rw [extend_node F x j.isLt, if_neg pre]

theorem backward (w : Wires F → Bit)
    (ok : ∀ a, Sat (triple F a) w) : Holds F (original F w) := by
  have sentinel : w (zero F) = 0 := by simpa [triple, sat_triple] using ok (.inl false)
  intro i
  have pos : 0 < F.width i := by
    by_contra! h
    have empty : ∃ j, F.width j = 0 := ⟨i, by omega⟩
    have bad : (0:Bit) = 1 := by
      simpa [triple, sat_triple, empty, sentinel] using ok (.inl true)
    exact zero_ne_one bad
  by_contra! none
  have active : ∀ j : ℕ, j ≤ F.width i → j = 0 ∨ w (node F i j) = 1 := by
    intro j hj
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      have ht : j < F.width i := hj
      let t : Fin (F.width i) := ⟨j,ht⟩
      have wrong : w (.inl (F.literal i t).1) ≠ (F.literal i t).2 := none t
      have link := ok (.inr ⟨i,t⟩)
      simp only [triple, sat_triple, show t.val = j from rfl] at link
      right
      by_cases z : j = 0
      · simpa only [if_pos z,sentinel,zero_ne_one,false_or,wrong] using link
      have on := (ih (by omega)).resolve_left z
      simpa [if_neg z,on,wrong] using link
  have endbit := (active _ le_rfl).resolve_left (by omega)
  simp [node, sentinel] at endbit

variable (e : Numbering F)

def rename (a : Lit (Wires F)) : Lit (Fin (2*L+1)) := (e.wire a.1,a.2)

def compiled (i : Fin (L+2)) : Clause (Fin (2*L+1)) :=
  let c := triple F (e.row.symm i)
  (rename F e c.1, rename F e c.2.1, rename F e c.2.2)

def decode (y : Fin (2*L+1) → Bit) : Fin L → Bit :=
  original F (y ∘ e.wire)

def encode (x : Fin L → Bit) : Fin (2*L+1) → Bit :=
  extend F x ∘ e.wire.symm

theorem recover (x : Fin L → Bit) : decode F e (encode F e x) = x := by
  funext i
  simp [decode, encode, original, extend]

theorem project (y : Fin (2*L+1) → Bit)
    (ok : ∀ i, Sat (compiled F e i) y) : Holds F (decode F e y) := by
  apply backward
  intro j
  simpa only [compiled, Equiv.symm_apply_apply, rename, sat_triple, Function.comp_apply]
    using ok (e.row j)

theorem lift (x : Fin L → Bit) (ok : Holds F x) :
    ∀ j, Sat (compiled F e j) (encode F e x) := by
  intro j
  simpa only [compiled, encode, rename, sat_triple, Function.comp_apply, Equiv.symm_apply_apply]
    using forward F x ok (e.row.symm j)

/-- For every numbering, the passage to triples is exact on each
fiber of the projection to the original variables. -/
theorem fiber (x : Fin L → Bit) :
    Holds F x ↔ ∃ y, decode F e y = x ∧ ∀ i, Sat (compiled F e i) y := by
  refine ⟨fun h => ⟨encode F e x, recover F e x, lift F e x h⟩,?_⟩
  rintro ⟨y,rfl,h⟩
  exact project F e y h

theorem few (L : ℕ) : L+2 ≤ (2*(2*L+1))^3 := by
  have a : 1 ≤ 2*(2*L+1) := by omega
  rw [pow_succ, pow_two]
  exact (show L+2 ≤ 2*(2*L+1) by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos a a))

end Direct.Chain
