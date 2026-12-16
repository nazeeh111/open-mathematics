import Balance

/-! A rowwise identity for the exact excess in the supporting-line bound.
It also counts the larger distances at each row of an attaining square. -/

namespace Balance
open Finset
variable {n : ℕ}

/-- The even integer directly below the mean for eligible orders. -/
def low (n : ℕ) : ℤ := ((n : ℤ)*(n+1)-2)/3

lemma low_arith (hn : n % 3 = 1) :
    3 * low n = (n : ℤ)*(n+1)-2 ∧ ∃ k : ℤ, low n = 2*k := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 3*m+1 := ⟨n/3, by omega⟩
  have hc : (n : ℤ) = 3*(m : ℤ)+1 := by omega
  have he : (n : ℤ)*(n+1)-2 = 9*((m : ℤ)*(m+1)) := by rw [hc]; ring
  obtain ⟨u, hu⟩ := Nat.even_mul_succ_self m
  have hmu : (m : ℤ) * (m+1) = u + (u : ℤ) := by exact_mod_cast hu
  unfold low
  rw [he, hmu]
  exact ⟨by omega, 3*(u : ℤ), by omega⟩

/-- Penalty for a single ordered pair, with argument 3D-n(n+1). -/
def slack (z : ℤ) := 3*|z|-z-8

lemma slack_bounds (x : ℤ) :
    0 ≤ slack (6*x-2) ∧ (slack (6*x-2) = 0 ↔ x = 0 ∨ x = 1) := by
  rw [slack, abs_eq_max_neg]
  omega

namespace Layout
variable (P : Layout n)

def window : Prop :=
  ∀ i j, i ≠ j → P.D i j = low n ∨ P.D i j = low n + 2

lemma pair_test (hn : n % 3 = 1) (i j : Fin n) :
    0 ≤ slack (P.centered i j) ∧
      (slack (P.centered i j) = 0 ↔ P.D i j = low n ∨ P.D i j = low n + 2) := by
  obtain ⟨h, k, hk⟩ := low_arith hn
  obtain ⟨z, hz⟩ := P.even_distance i j
  have hx : P.centered i j = 6*(z-k)-2 := by unfold centered; omega
  rw [hx]
  have hs := slack_bounds (z-k)
  omega

private lemma sum_off (f : Fin n → ℤ) (i : Fin n) :
    (∑ j, if j = i then 0 else f j) = (∑ j, f j) - f i := by
  have h : ∀ j, (if j = i then 0 else f j) = f j - (if j = i then f j else 0) := by
    intro j
    split <;> simp
  simp_rw [h]
  simp [sum_sub_distrib]

theorem centered_off (i : Fin n) :
    (∑ j, if j = i then 0 else P.centered i j) = 0 := by
  rw [sum_off]
  simp only [centered, P.diag, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith [P.row_total i]

/-- Ordered sum of penalties, with the diagonal excluded. -/
def totalSlack : ℤ :=
  ∑ i, ∑ j, if j = i then 0 else slack (P.centered i j)

theorem off_abs :
    (∑ i, ∑ j, if j = i then (0 : ℤ) else |P.centered i j|) = 2 * P.triple := by
  let f := fun i j : Fin n => if i < j then |P.centered i j| else 0
  have split (i j : Fin n) :
      (if j = i then (0 : ℤ) else |P.centered i j|) = f i j + f j i := by
    have hs : P.centered j i = P.centered i j := by
      unfold centered
      rw [P.symmetric j i]
    rcases lt_trichotomy i j with h|h|h
    · simp [f, h, not_lt.mpr h.le, h.ne']
    · subst j; simp [f]
    · simp [f, h, not_lt.mpr h.le, h.ne, hs]
  simp_rw [split, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i), two_mul]
  rfl

theorem slack_identity :
    P.totalSlack = 6 * P.triple - 8 * (n : ℤ)*(n-1) := by
  have split (i j : Fin n) :
      (if j = i then 0 else slack (P.centered i j)) =
        3*(if j = i then 0 else |P.centered i j|) -
        (if j = i then 0 else P.centered i j) - (if j = i then 0 else 8) := by
    by_cases h : j = i <;> simp [h, slack]
  have count (i : Fin n) : (∑ j, if j = i then 0 else (8 : ℤ)) = n*8-8 := by
    rw [sum_off (fun _ => 8) i]
    simp
  unfold totalSlack
  simp_rw [split, sum_sub_distrib, ← mul_sum, P.centered_off, count]
  rw [P.off_abs]
  simp only [sum_const_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem nonnegative (hn : n % 3 = 1) : 0 ≤ P.totalSlack := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · exact (P.pair_test hn i j).1

theorem zero_iff (hn : n % 3 = 1) : P.totalSlack = 0 ↔ P.window := by
  have hp (i j : Fin n) : 0 ≤ (if j = i then 0 else slack (P.centered i j)) := by
    split
    · exact le_rfl
    · exact (P.pair_test hn i j).1
  unfold totalSlack
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => hp i j)]
  constructor
  · intro h i j hij
    have hj := (sum_eq_zero_iff_of_nonneg (fun t _ => hp i t)).mp
      (h i (mem_univ i)) j (mem_univ j)
    rw [if_neg (Ne.symm hij)] at hj
    exact (P.pair_test hn i j).2.mp hj
  · intro h i _
    apply sum_eq_zero
    intro j _
    split
    · rfl
    · exact (P.pair_test hn i j).2.mpr (h i j (Ne.symm ‹j ≠ i›))

theorem equality_int (hn : n % 3 = 1) :
    3 * P.triple = 4*(n : ℤ)*(n-1) ↔ P.window := by
  rw [← P.zero_iff hn, P.slack_identity]
  constructor <;> intro h <;> linarith

theorem equality (hn : n % 3 = 1) :
    P.imbalance = 4*(n : ℚ)*(n-1)/9 ↔ P.window := by
  rw [← P.equality_int hn, imbalance]
  have hc : ((3*P.triple : ℤ) : ℚ) = (4*(n:ℤ)*(n-1) : ℤ) ↔
      3*P.triple = 4*(n:ℤ)*(n-1) := Rat.intCast_inj
  rw [← hc]
  push_cast
  constructor <;> intro h <;> linarith

theorem lower (hn : n % 3 = 1) : 4*(n : ℚ)*(n-1)/9 ≤ P.imbalance := by
  have h := P.nonnegative hn
  rw [P.slack_identity] at h
  have z : 4*(n : ℤ)*(n-1) ≤ 3*P.triple := by linarith
  have q : 4*(n : ℚ)*(n-1) ≤ 3*(P.triple : ℚ) := by exact_mod_cast z
  unfold imbalance
  linarith

theorem long_degree (hn : n % 3 = 1) (hw : P.window) (i : Fin n) :
    3 * #{j : Fin n | j ≠ i ∧ P.D i j = low n + 2} = n-1 := by
  have ht := P.centered_off i
  have hl := (low_arith hn).1
  have point (j : Fin n) :
      (if j = i then 0 else P.centered i j) =
      6*(if j ≠ i ∧ P.D i j = low n + 2 then (1 : ℤ) else 0) -
        (if j = i then 0 else 2) := by
    by_cases hj : j = i
    · simp [hj]
    · have hd := hw i j (Ne.symm hj)
      unfold centered
      split_ifs <;> omega
  have ct : (∑ j, if j = i then 0 else (2 : ℤ)) = n*2-2 := by
    rw [sum_off (fun _ => 2) i]
    simp
  simp_rw [point, sum_sub_distrib, ← mul_sum, sum_boole, ct] at ht
  omega

end Layout
end Balance
