import PathBridge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Iteration in the local span comparison. The hypotheses display the two
combinatorial inequalities proved by the changes to cyclic words.
No estimate about numbers of paths is an axiom.
-/
namespace Adam.Span

set_option exponentiation.threshold 26000
set_option maxRecDepth 36000

theorem iterate (D q : ℕ) (M : ℕ → ℕ) (k : ℕ)
    (step : ∀ j < k, D * M j ≤ 2^19 * q * 2^(10*j) * M (j+1)) :
    D^k * M 0 ≤ (2^19*q)^k * 2^(5*(k*(k-1))) * M k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have recStep := ih (fun j h => step j (Nat.lt_succ_of_lt h))
    have now := step k (Nat.lt_succ_self k)
    have exp : 5*((k+1)*k) = 5*(k*(k-1))+10*k := by
      cases k with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    calc
      D^(k+1) * M 0 = D * (D^k * M 0) := by ring
      _ ≤ D * ((2^19*q)^k * 2^(5*(k*(k-1))) * M k) := Nat.mul_le_mul_left _ recStep
      _ = (2^19*q)^k * 2^(5*(k*(k-1))) * (D * M k) := by ring
      _ ≤ (2^19*q)^k * 2^(5*(k*(k-1))) * (2^19*q*2^(10*k)*M (k+1)) :=
        Nat.mul_le_mul_left _ now
      _ = (2^19*q)^(k+1) * 2^(5*((k+1)*(k+1-1))) * M (k+1) := by
        rw [Nat.add_sub_cancel, exp, pow_add]
        ring

theorem exponent : (2:ℕ)^101 * (2^19)^60 * 2^(5*60*59) < (2^1280)^20 := by decide

theorem contradiction_bound (D q : ℕ) (M : ℕ → ℕ)
    (hd : 0 < D) (hq : 0 < q) (hm : 0 < M 0)
    (step : ∀ j < 60, D * M j ≤ 2^19 * q * 2^(10*j) * M (j+1))
    (cost : M 60 ≤ 2^101 * D^20 * M 0) :
    D^2 < 2^1280 * q^3 := by
  by_contra! le
  have h := iterate D q M 60 step
  have lt : 2^101 * (2^19)^60 * 2^(5*60*59) * (q^60 * D^20 * M 0) <
      (2^1280)^20 * (q^60 * D^20 * M 0) :=
    Nat.mul_lt_mul_of_pos_right exponent
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hq) (Nat.pow_pos hd)) hm)
  have h' := Nat.pow_le_pow_left le 20
  have impossible : D^60 * M 0 < D^60 * M 0 := by
    calc
      _ ≤ (2^19*q)^60 * 2^(5*60*59) * M 60 := h
      _ ≤ (2^19*q)^60 * 2^(5*60*59) * (2^101 * D^20 * M 0) :=
        Nat.mul_le_mul_left _ cost
      _ = 2^101 * (2^19)^60 * 2^(5*60*59) * (q^60 * D^20 * M 0) := by ring
      _ < (2^1280)^20 * (q^60 * D^20 * M 0) := lt
      _ = (2^1280 * q^3)^20 * (D^20 * M 0) := by ring
      _ ≤ (D^2)^20 * (D^20 * M 0) := Nat.mul_le_mul_right _ h'
      _ = D^60 * M 0 := by ring
  exact (Nat.lt_irrefl _ impossible)

theorem scale_slack : (2:ℕ)^20 * 2^(10*60) < 2^640 := by decide

open Finset OMA.S_opg_adams_conjecture OMA.AdamBridge

/-- The shifted comparison in the first merging lemma. Each column
of the array P follows the second cycle in reverse order. The arbitrary
permutation s sends its index at the start to its index at the end. -/
theorem shifted_switch {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (s : Equiv.Perm α) (r : ℕ) (P : ℕ → α → Prop)
    (size : Fintype.card α < A.card + B.card)
    (start : ∀ a ∈ A, P 0 a) (last : ∀ a, s a ∈ B → ¬ P r a) :
    ∃ i < r, ∃ a, P i a ∧ ¬ P (i+1) a := by
  have same : (A.image s).card = A.card := card_image_of_injective A s.injective
  have eq := card_union_add_card_inter (A.image s) B
  have small := card_le_univ (A.image s ∪ B)
  have pos : 0 < (A.image s ∩ B).card := by omega
  obtain ⟨u, hu⟩ := card_pos.mp pos
  obtain ⟨ua, ub⟩ := mem_inter.mp hu
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ua
  by_contra! bad
  have all (i : ℕ) (hi : i ≤ r) : P i a := by
    induction i with
    | zero => exact start a ha
    | succ i ih =>
      exact bad i hi a (ih (Nat.le_of_succ_le hi))
  exact last a ub (all r le_rfl)

noncomputable section

variable {n : ℕ}

def mass (T : Fin n → Fin n → Prop) (S : Finset (Fin n × Fin n)) : ℕ :=
  ∑ e ∈ S, (pathCount T e.1 e.2 + pathCount T e.2 e.1)

def augmented (T : Fin n → Fin n → Prop) (S : Finset (Fin n × Fin n)) : ℕ :=
  ∑ e ∈ S, pathCount T e.1 e.2

/-- F j is one maximizing set at each scale. These need not be nested.
The candidate set S contains all of them. The two estimates on concrete
path counts are the maps before absorption, and the reverse comparison. -/
theorem span_descent (T : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ T i i) (ht : ∀ i j, i ≠ j → (T i j ↔ ¬ T j i))
    (D h : ℕ) (F : ℕ → Finset (Fin n × Fin n))
    (hd : 0 < D) (hh : 0 < h) (big : 2^1280 * h^3 ≤ D^2)
    (S : Finset (Fin n × Fin n))
    (initial : (F 0).Nonempty) (inside : ∀ j ≤ 60, F j ⊆ S)
    (arcs : ∀ e ∈ S, T e.1 e.2)
    (maps : ∀ j < 60, 8 * D * augmented T (F j) ≤
      (8 * 6336 * 16) * h * 2^(10*j) * mass T (F (j+1)) + D * mass T (F j))
    (recover : mass T (F 60) ≤ 2^101 * D^20 * mass T (F 0)) :
    ∃ e ∈ S, (cycles (reverse T e.1 e.2)).ncard < (cycles T).ncard := by
  obtain ⟨e, he⟩ := initial
  have hm : 0 < mass T (F 0) := by
    have hx := one_le_pathCount T hirr e.1 e.2 (arcs e (inside 0 (by decide) he))
    have hy := single_le_sum (f := fun f : Fin n × Fin n =>
        pathCount T f.1 f.2 + pathCount T f.2 f.1)
      (s := F 0) (fun _ _ => Nat.zero_le _) he
    unfold mass
    exact lt_of_lt_of_le (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)) hy
  by_contra! bad
  have step (j : ℕ) (hj : j < 60) :
      D * mass T (F j) ≤ 2^19 * h * 2^(10*j) * mass T (F (j+1)) := by
    have atMost : mass T (F j) ≤ 2 * augmented T (F j) := by
      unfold mass augmented
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro u hu
      have he' := inside j hj.le hu
      have no := not_lt.mpr (bad u he')
      have large := mt (decrease_of_paths T hirr ht u.1 u.2 (arcs u he')) no
      omega
    have upper := maps j hj
    have lower := Nat.mul_le_mul_left (4*D) atMost
    have absorb : 3 * (D * mass T (F j)) ≤
        (8 * 6336 * 16) * h * 2^(10*j) * mass T (F (j+1)) := by
      nlinarith only [upper, lower]
    have nonneg := Nat.zero_le (h * 2^(10*j) * mass T (F (j+1)))
    nlinarith only [absorb, nonneg]
  exact Nat.not_lt_of_le big (contradiction_bound D h (fun j => mass T (F j)) hd hh hm
    step recover)

end
end Adam.Span
