import PCData
import PCOrder

/-!
Finite checks of all weights, defining brackets and transfer words.
The support test for a word is a remainder modulo a power of two.
-/

namespace UniversalInvolutionGroup.PC

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && allBelow p k

theorem allBelow_spec {p : Nat → Bool} {n : Nat} (h : allBelow p n = true)
    {i : Nat} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    · exact ih h.2 (by omega)

theorem word_single {n : Nat} (i : Fin n) : word n (2^i.val) = [i] := by
  have first : ((List.finRange n).take i.val).filter
      (fun j => (2^i.val : Nat).testBit j.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj h
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hj
    rw [List.getElem_take, List.getElem_finRange] at he
    rw [List.length_take] at hk
    have e : k = j.val := congrArg Fin.val he
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    omega
  have last : ((List.finRange n).drop (i.val+1)).filter
      (fun j => (2^i.val : Nat).testBit j.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj h
    have le := in_suffix.mp hj
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    omega
  unfold word
  rw [← List.take_append_drop i.val (List.finRange n), List.filter_append,first,
    List.nil_append,suffix_cons i,List.filter_cons,Nat.testBit_two_pow_self,if_pos rfl,last]

theorem word_zero (n : Nat) : word n 0 = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro i _
  simp

theorem bit_above {x t k : Nat} (h : x % 2^t = 0) (b : x.testBit k = true) :
    t ≤ k := by
  by_cases p : k < t
  · have a := Nat.testBit_mod_two_pow x t k
    simp [h,p,b] at a
  · omega

/-- First index of the indicated weight, saturating beyond class ten. -/
def start (t : Nat) := if t < 2 then 0 else if t = 2 then 4 else if t = 3 then 10
  else if t = 4 then 18 else if t = 5 then 36 else if t = 6 then 60
  else if t = 7 then 104 else if t = 8 then 164 else if t = 9 then 224
  else if t = 10 then 256 else 268

def marks (i : Fin 4) : Fin 268 := ⟨i.val,by omega⟩

theorem table_bounds (i : Fin 268) :
    1 ≤ table.weight i ∧ table.weight i ≤ 10 ∧ (table.weight i = 1 ↔ i.val < 4) :=
  (by decide +kernel : ∀ i : Fin 268,
    1 ≤ table.weight i ∧ table.weight i ≤ 10 ∧ (table.weight i = 1 ↔ i.val < 4)) i

theorem table_cut (k : Fin 268) {t : Nat} (ht : t ≤ 20) :
    start t ≤ k.val ↔ t ≤ table.weight k :=
  (by decide +kernel : ∀ k : Fin 268, ∀ t : Fin 21,
    start t.val ≤ k.val ↔ t.val ≤ table.weight k) k ⟨t,by omega⟩

theorem table_mono {i j : Fin 268} (h : i ≤ j) : table.weight i ≤ table.weight j := by
  have ht := (table_bounds i).2.1
  apply (table_cut j (by omega : table.weight i ≤ 20)).mp
  exact Nat.le_trans ((table_cut i (by omega : table.weight i ≤ 20)).mpr (Nat.le_refl _)) h

def gradeTest (i j : Nat) : Bool :=
  let v := correction i j
  v == 0 || (v % 2^(i+1) == 0 && v % 2^(start (weight i + weight j)) == 0)

theorem grades_checked : allBelow (fun i => allBelow (gradeTest i) i) 268 = true := by
  decide +kernel

theorem table_graded : ∀ i j, j < i → ∀ k ∈ word 268 (table.tail i j),
    i < k ∧ table.weight i + table.weight j ≤ table.weight k := by
  intro i j h k hk
  have q : gradeTest i.val j.val = true :=
    allBelow_spec (allBelow_spec grades_checked i.isLt) h
  simp only [gradeTest, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at q
  have b : (correction i.val j.val).testBit k.val = true := (List.mem_filter.mp hk).2
  rcases q with z|⟨gt,wt⟩
  · simp [z] at b
  · have hi := (table_bounds i).2.1
    have hj := (table_bounds j).2.1
    exact ⟨bit_above gt b, (table_cut k (by omega : table.weight i + table.weight j ≤ 20)).mp
      (bit_above wt b)⟩

theorem table_strict : Strict table :=
  fun i j h k hk => (table_graded i j h k hk).1

theorem table_limit (i j : Fin 268) : table.tail i j < 2^268 :=
  Nat.mod_lt _ (Nat.two_pow_pos 268)

theorem table_empty {i j : Fin 268} (h : j < i) (high : 10 < table.weight i + table.weight j) :
    word 268 (table.tail i j) = [] := by
  cases e : word 268 (table.tail i j) with
  | nil => rfl
  | cons k l =>
    have hk := (table_graded i j h k (by rw [e]; exact List.mem_cons_self)).2
    have hle := (table_bounds k).2.1
    omega

theorem table_empty_nat {i j : Fin 268} (h : j < i)
    (high : 10 < table.weight i + table.weight j) : table.tail i j = 0 := by
  have he := table_empty h high
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 268
  · let u : Fin 268 := ⟨k,hk⟩
    have hn := List.filter_eq_nil_iff.mp he u (all_indices _)
    exact (Bool.eq_false_iff.mpr hn).trans (by simp)
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 268 ≤ k)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (table_limit i j) le)]
    simp

def parentTest (k : Nat) : Bool :=
  let i := leftParent k
  let j := rightParent k
  decide (k < 4) || (decide (j < i) && decide (i < k) &&
    weight i + weight j == weight k && correction i j == 2^k)

theorem parents_checked : allBelow parentTest 268 = true := by
  decide +kernel

theorem table_parent (k : Fin 268) (h : 4 ≤ k.val) :
    ∃ i j : Fin 268, i.val = leftParent k.val ∧ j.val = rightParent k.val ∧
      j < i ∧ i < k ∧ table.weight i + table.weight j = table.weight k ∧
      table.tail i j = 2^k.val := by
  have e := allBelow_spec parents_checked k.isLt
  simp only [parentTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  rcases e with h'|⟨⟨⟨hji,hik⟩,hw⟩,hc⟩
  · omega
  exact ⟨⟨_,Nat.lt_trans hik k.isLt⟩,⟨_,Nat.lt_trans hji (Nat.lt_trans hik k.isLt)⟩,
    rfl,rfl,hji,hik,hw,hc⟩

theorem table_defines : Defines table marks := by
  intro k
  by_cases h : k.val < 4
  · exact Or.inl ⟨⟨_,h⟩,rfl⟩
  obtain ⟨i,j,_,_,hji,hik,_,hc⟩ := table_parent k (by omega)
  exact Or.inr ⟨i,j,hji,hik,by rw [hc,word_single]⟩

#print axioms table_graded
#print axioms table_defines

end UniversalInvolutionGroup.PC
