import Completion
import Equality

/-!
# Counting uncontrolled pairs after the lift

The hypothesis is an injective position rectangle with the indicated
class sums and fixed orders on classes. The conclusion supplies the
ordinary Latin square and a bound on its unordered exceptions, including
all pairs involving added rows.
-/

namespace Balance.Groups
open Finset
variable {n b : ℕ}

def miss (P : Layout n) (i j : Fin n) : ℕ :=
  if P.D i j = low n ∨ P.D i j = low n + 2 then 0 else 1

def failures (P : Layout n) : ℕ :=
  ∑ i, ∑ j, if i < j then miss P i j else 0

lemma twice (P : Layout n) :
    2 * failures P = ∑ i, ∑ j, if i = j then 0 else miss P i j := by
  have h (i j : Fin n) : (if i = j then 0 else miss P i j) =
      (if i < j then miss P i j else 0) + (if j < i then miss P j i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · subst i; simp
    · simp [h,h.ne',not_lt.mpr h.le,miss,P.symmetric j i]
  simp_rw [h, sum_add_distrib]
  rw [two_mul]
  congr 1
  exact sum_comm

def allowed (g : Fin n → Fin b) (E : Fin b → Finset (Fin b)) (i j : Fin n) : Prop :=
  g j ∉ insert (g i) (E (g i))

theorem exceptions (P : Layout n) (s : Finset (Fin n)) (g : Fin n → Fin b)
    (E : Fin b → Finset (Fin b)) (m D : ℕ) (hm : ∀ k, #{i ∈ s | g i = k} ≤ m)
    (hE : ∀ k, #(E k) ≤ D)
    (h : ∀ i ∈ s, ∀ j ∈ s, allowed g E i j →
      P.D i j = low n ∨ P.D i j = low n + 2) :
    2 * failures P ≤ 2*n*(n-s.card) + n*((D+1)*m) := by
  let exc (i : Fin n) :=
    (insert (g i) (E (g i))).biUnion fun k => s.filter (fun j => g j = k)
  have hcard (i) : #(exc i) ≤ (D+1)*m := by
    calc
      _ ≤ ∑ k ∈ insert (g i) (E (g i)), #{j ∈ s | g j = k} := card_biUnion_le
      _ ≤ ∑ _k ∈ insert (g i) (E (g i)), m := sum_le_sum fun k _ => hm k
      _ = #(insert (g i) (E (g i))) * m := by simp
      _ ≤ (D+1)*m := Nat.mul_le_mul_right _ ((card_insert_le _ _).trans
        (Nat.add_le_add_right (hE _) _))
  have he (i j : Fin n) : (if i = j then 0 else miss P i j) ≤
      (if i ∈ sᶜ then 1 else 0) + (if j ∈ sᶜ then 1 else 0)
        + (if j ∈ exc i then 1 else 0) := by
    by_cases eq : i = j
    · rw [if_pos eq]; exact Nat.zero_le _
    rw [if_neg eq]
    have small : miss P i j ≤ 1 := by unfold miss; split <;> decide
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · by_cases ha : allowed g E i j
        · rw [miss, if_pos (h i hi j hj ha)]; exact Nat.zero_le _
        · have hmj : j ∈ exc i := mem_biUnion.mpr ⟨g j, not_not.mp ha,mem_filter.mpr ⟨hj,rfl⟩⟩
          rw [if_pos hmj]; omega
      · rw [if_pos (mem_compl.mpr hj)]; omega
    · rw [if_pos (mem_compl.mpr hi)]; omega
  rw [twice]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans ?_
  have count (t : Finset (Fin n)) : (∑ j, if j ∈ t then (1:ℕ) else 0) = t.card := by
    rw [sum_boole]; simp
  simp only [sum_add_distrib, count, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    ← mul_sum]
  simp only [card_compl,Fintype.card_fin,Nat.cast_id]
  have ht : ∑ i, #(exc i) ≤ n*((D+1)*m) := by
    simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hcard i)
  nlinarith

theorem lift_count {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset (Fin n)) (p : Rows n) (hp : PartialLatin p s)
    (g : Fin n → Fin b) (E : Fin b → Finset (Fin b)) (m D : ℕ)
    (hm : ∀ k, #{i ∈ s | g i = k} ≤ m) (hE : ∀ k, #(E k) ≤ D)
    (pattern : Fin n → ι) (c : Fin n → ι → ℤ)
    (mean : ∀ r ∈ s, ∀ j,
      ∑ u ∈ univ.filter (fun u => pattern u = j), ((p r u).val : ℤ) =
        (#{u | pattern u = j} : ℤ) * c r j)
    (ordered : ∀ r ∈ s, ∀ t ∈ s, allowed g E r t → ∀ j,
      (∀ u ∈ univ.filter (fun u => pattern u = j), (p r u).val ≤ (p t u).val) ∨
      (∀ u ∈ univ.filter (fun u => pattern u = j), (p t u).val ≤ (p r u).val))
    (targets : ∀ r ∈ s, ∀ t ∈ s, allowed g E r t →
      let B := ∑ j, (#{u | pattern u = j} : ℤ) * |c r j - c t j|
      B = low n ∨ B = low n+2) :
    ∃ L : Fin n → Fin n → Fin n, ∃ hL : IsLatin L,
      2 * failures (layoutOf hL) ≤ 2*n*(n-s.card) + n*((D+1)*m) := by
  obtain ⟨L,hL,h⟩ := realize s p hp pattern c (allowed g E) mean ordered
  refine ⟨L,hL,exceptions _ s g E m D hm hE ?_⟩
  intro r hr t ht ha
  rw [h r hr t ht ha]
  exact targets r hr t ht ha

end Balance.Groups
