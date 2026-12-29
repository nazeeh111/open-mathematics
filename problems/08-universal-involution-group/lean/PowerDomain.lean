import PowerSamples
import PowerExclusion
import PowerFunctions
import PCTable

/-!
Coordinates and sampling domains for the 268-generator table. The
enumeration of the first two layers is unrestricted. Later tests use
at most one generator from the first layer of either element.
-/

namespace UniversalInvolutionGroup.PC.Power

open Grid

abbrev Index := Fin 268
abbrev Two := Sum Index Index

def marksBefore (i : Index) : List Index :=
  match i.val with
  | 1 => [0]
  | 2 => [0,1]
  | 3 => [0,1,2]
  | _ => []

theorem prior_lt {i j : Index} (h : j ∈ marksBefore i) : j < i := by
  have all : ∀ i : Index, (marksBefore i).all (fun u => decide (u < i)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (all i) j h)

def letters := List.finRange 268

theorem nd_letters : letters.Nodup :=
  (fin_order 268).imp (fun {_ _} h => Fin.ne_of_lt h)

theorem order_letters : letters.Pairwise (fun i j => j ∉ marksBefore i) :=
  (fin_order 268).imp (fun {_ _} h hm => (Nat.lt_asymm h (prior_lt hm)))

def pairLetters : List Two := letters.map Sum.inl ++ letters.map Sum.inr
def pairWeight : Two → Nat := Sum.elim table.weight table.weight

def pairBan : Two → List Two
  | .inl i => (marksBefore i).map .inl
  | .inr i => (marksBefore i).map .inr

theorem nd_pairLetters : pairLetters.Nodup := by
  have h := nd_letters
  rw [pairLetters, List.Nodup, List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · exact List.pairwise_map.mpr (h.imp (fun {_ _} hn he => hn (Sum.inl.inj he)))
  · exact List.pairwise_map.mpr (h.imp (fun {_ _} hn he => hn (Sum.inr.inj he)))
  · simp

theorem all_pairLetters (i : Two) : i ∈ pairLetters := by
  cases i <;> simp [pairLetters, letters, fin_mem]

theorem order_pairLetters : pairLetters.Pairwise (fun i j => j ∉ pairBan i) := by
  rw [pairLetters, List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · simp only [List.pairwise_map, pairBan, List.mem_map, Sum.inl.injEq, exists_eq_right]
    exact order_letters
  · simp only [List.pairwise_map, pairBan, List.mem_map, Sum.inr.injEq, exists_eq_right]
    exact order_letters
  · simp [pairBan]

theorem no_self (i : Index) : i ∉ marksBefore i :=
  fun h => Nat.lt_irrefl _ (prior_lt h)

theorem pair_no_self (i : Two) : i ∉ pairBan i := by
  cases i <;> simp [pairBan, no_self]

theorem pair_compat (x : Two → Bool) :
    Compatible pairBan x ↔ Compatible marksBefore (fun i => x (.inl i)) ∧
      Compatible marksBefore (fun i => x (.inr i)) := by
  constructor
  · intro h
    exact ⟨fun i hi j hj => h (.inl i) hi (.inl j) (List.mem_map_of_mem hj),
      fun i hi j hj => h (.inr i) hi (.inr j) (List.mem_map_of_mem hj)⟩
  · rintro ⟨a,b⟩ (i|i) hi j hj
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      exact a i hi k hk
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      exact b i hi k hk

def unaryCols (a : Nat → Nat) : Column Index := fun i => a i.val
def binaryCols (a : Nat → Nat) : Column Two :=
  Sum.elim (unaryCols a) (fun j => a (268 + j.val))

/-- Encode a Boolean coordinate function as an ordinary input mask. -/
def input (x : Index → Bool) := mask letters x

theorem input_bit (x : Index → Bool) (i : Index) : atBit i (input x) = x i :=
  Bool.eq_iff_iff.mpr (by simp [input, atBit, mask_bit, letters, fin_mem])

def both (x : Two → Bool) : Nat × Nat :=
  (input (fun i => x (.inl i)), input (fun i => x (.inr i)))

theorem both_bit (x : Two → Bool) (i : Two) : pairVar i (both x) = x i := by
  cases i <;> simp [pairVar, both, input_bit]

variable {A : Type} (C : Coordinates table A)

theorem square_form (i : Index) :
    Form table.weight (table.weight i) (fun x => sqBit C i (input x)) := by
  apply (square_weight C ⟨table_graded⟩ i).pull input
  intro j
  simp only [input_bit]
  exact .var j

theorem pair_form (i : Index) :
    Form pairWeight (table.weight i) (fun x => pairBit C i (both x)) := by
  apply (commutator_square_weight C ⟨table_graded⟩ i).pull both
  intro j
  simp only [both_bit]
  exact .var j

#print axioms square_form
#print axioms pair_form

end UniversalInvolutionGroup.PC.Power
