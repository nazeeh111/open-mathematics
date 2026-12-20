import MarginBudget

/-! Energy and distance restrictions for five nonzero residues. -/
namespace Legendre.Five
open Finset MarginBudget
set_option maxHeartbeats 2200000

def hit (z : ℤ) : ℤ := if z = 5 ∨ z = -5 then 1 else 0

private lemma cheap (z : ℤ) (h : z % 2 = 1) : 0 ≤ cost z := by
  have a := divisible z h
  have b : -9 ≤ cost z := by
    unfold cost count
    split_ifs <;> linarith [sq_nonneg z]
  omega

private lemma decode (z : ℤ) (h : z % 2 = 1) (k : cost z ≤ 24) :
    (z = -5 ∨ z = -3 ∨ z = -1 ∨ z = 1 ∨ z = 3 ∨ z = 5) ∧
    cost z = 24 * hit z := by
  have t : z^2 ≤ 33 := by
    unfold cost count at k
    split_ifs at k <;> linarith
  have m : -6 < z ∧ z < 6 := by
    constructor
    · by_contra! a
      linarith [mul_nonneg (show 0 ≤ -6-z by omega) (show 0 ≤ 6-z by omega)]
    · by_contra! a
      linarith [mul_nonneg (show 0 ≤ z-6 by omega) (show 0 ≤ z+6 by omega)]
  have u : z = -5 ∨ z = -3 ∨ z = -1 ∨ z = 1 ∨ z = 3 ∨ z = 5 := by omega
  refine ⟨u, ?_⟩
  rcases u with a|a|a|a|a|a <;> rw [a] <;> decide

def small (x : N → ℤ) : Prop := ∀ i,
    x i = -5 ∨ x i = -3 ∨ x i = -1 ∨ x i = 1 ∨ x i = 3 ∨ x i = 5

private theorem read_row (x : N → ℤ) (hx : ∀ i, x i % 2 = 1)
    (h : extra x ≤ 24) : small x ∧ extra x = 24 * ∑ i, hit (x i) := by
  have k : ∀ i, cost (x i) ≤ 24 := by
    intro i
    apply le_trans _ h
    exact single_le_sum (f := fun j => cost (x j)) (fun j _ => cheap _ (hx j)) (mem_univ i)
  refine ⟨fun i => (decode _ (hx i) (k i)).1, ?_⟩
  rw [mul_sum]
  exact sum_congr rfl fun i _ => (decode _ (hx i) (k i)).2

theorem one_five (x y : N → ℤ) (hx : ∀ i, x i % 2 = 1) (hy : ∀ i, y i % 2 = 1)
    (he : corr x 0 + corr y 0 = 650) (hs : size x + size y = 5) :
    small x ∧ small y ∧ (∑ i, hit (x i)) + (∑ i, hit (y i)) = 1 := by
  have h := (budget x y hx hy he).2.2
  have a : 0 ≤ extra x := sum_nonneg fun i _ => cheap _ (hx i)
  have b : 0 ≤ extra y := sum_nonneg fun i _ => cheap _ (hy i)
  have u := read_row x hx (by omega)
  have v := read_row y hy (by omega)
  exact ⟨u.1, v.1, by omega⟩

def edge (d s : N) : ℤ := if d = s ∨ d = -s then 1 else 0

private theorem about (d s : N) : 0 ≤ edge d s ∧ edge d s ≤ 1 := by
  unfold edge
  split <;> decide

private theorem neg (d s : N) : edge d (-s) = edge d s := by
  simp only [edge, neg_neg, or_comm]

/-- The two positive products have differences u and f.
The negative products are at m and n, with f = m - n. -/
theorem progression (u f m n : N) (hm : m ≠ 0) (hn : n ≠ 0)
    (ht : f = m - n)
    (h : ∀ d, 3 ∣ edge d u + edge d f - edge d m - edge d n) :
    (m = -f ∧ n = -(f+f) ∨ m = f+f ∧ n = f) ∧ (u = f+f ∨ u = -(f+f)) := by
  have eq (d : N) : edge d u + edge d f = edge d m + edge d n := by
    have := h d
    have a := about d u
    have b := about d f
    have c := about d m
    have e := about d n
    omega
  have hk : edge f m = 1 ∨ edge f n = 1 := by
    have a := eq f
    have b := about f u
    have c := about f m
    have d := about f n
    have z : edge f f = 1 := by simp [edge]
    omega
  have cases : (m = -f ∧ n = -(f+f)) ∨ (m = f+f ∧ n = f) := by
    simp only [edge, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at hk
    rcases hk with (e|e)|(e|e)
    · exact (hn (by rw [e] at ht; exact (sub_eq_self.mp ht.symm))).elim
    · have a : m = -f := by rw [e, neg_neg]
      have b : n = m - f := by rw [ht]; ring
      exact Or.inl ⟨a, by rw [b, a]; ring⟩
    · have b : m = f + n := by rw [ht]; ring
      exact Or.inr ⟨by rw [b, e], e.symm⟩
    · have b : m = f + n := by rw [ht]; ring
      exact (hm (by rw [b, e]; ring)).elim
  have q := eq (f+f)
  have z : edge (f+f) (f+f) = 1 := by simp [edge]
  have w : edge (f+f) u = 1 := by
    rcases cases with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b,neg,neg] at q
      omega
    · rw [a,b] at q
      omega
  refine ⟨cases, ?_⟩
  unfold edge at w
  split at w
  · next h => exact h.elim (fun a => Or.inl a.symm) (fun a => Or.inr (by rw [a, neg_neg]))
  · omega

end Legendre.Five
