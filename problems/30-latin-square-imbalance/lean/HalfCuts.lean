import Frame

/-!
# Energies of signs at the cuts of one symbol

The sign profile of a half has the largest possible prefix sums.
In every order of any balanced signs the odd cuts cost at least one
unit each. Equality in this last estimate forces every even cut to vanish.
-/

namespace Balance.Frame
open Finset
variable {n m : ℕ}

def ps (f : Fin n → Fin n) (x : Vec n) (j : ℕ) : ℤ :=
  ∑ i, if (f i).val < j then x i else 0

def half (m : ℕ) (f : Fin n → Fin n) : Vec n :=
  fun i => if (f i).val < m then 1 else -1

lemma before_card {f : Fin n → Fin n} (hf : Function.Bijective f) (j : ℕ) (hj : j ≤ n) :
    (∑ i, if (f i).val < j then (1 : ℤ) else 0) = j := by
  rw [Fintype.sum_bijective _ hf _ (fun i => if i.val < j then (1 : ℤ) else 0)
        (fun i => rfl)]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < j then (1 : ℤ) else 0), ← sum_filter]
  have e : (range n).filter (fun k => k < j) = range j := by
    ext k
    simp only [mem_range, mem_filter]
    omega
  rw [e]
  simp

lemma signs (m : ℕ) (f : Fin n → Fin n) (i : Fin n) :
    half m f i = 1 ∨ half m f i = -1 := by
  unfold half
  split <;> simp

lemma center_half {f : Fin n → Fin n} (hf : Function.Bijective f) (hn : n = 2*m) :
    ∑ i, half m f i = 0 := by
  have e (i : Fin n) : half m f i = 2*(if (f i).val < m then (1 : ℤ) else 0) - 1 := by
    unfold half
    split <;> norm_num
  simp only [e, sum_sub_distrib, ← mul_sum, before_card hf m (by omega),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

lemma norm_sign {x : Vec n} (hs : ∀ i, x i = 1 ∨ x i = -1) :
    normSq x = n := by
  have e (i : Fin n) : x i ^ 2 = 1 := by rcases hs i with h|h <;> norm_num [h]
  simp [normSq, e]

lemma ps_half {f : Fin n → Fin n} (hf : Function.Bijective f) (hn : n = 2*m)
    {j : ℕ} (hj : j ≤ n) :
    ps f (half m f) j = if j ≤ m then (j:ℤ) else (n:ℤ)-j := by
  by_cases h : j ≤ m
  · rw [if_pos h, ← before_card hf j hj]
    unfold ps
    refine sum_congr rfl fun i _ => ?_
    unfold half
    split_ifs <;> omega
  · rw [if_neg h]
    have aux (i : Fin n) : (if (f i).val < j then half m f i else 0) =
        half m f i + 1 - (if (f i).val < j then (1:ℤ) else 0) := by
      unfold half
      split_ifs <;> omega
    simp only [ps, aux, sum_sub_distrib, sum_add_distrib, center_half hf hn,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, before_card hf j hj,
      zero_add, mul_one]

lemma ps_total {f : Fin n → Fin n} (x : Vec n) : ps f x n = ∑ i, x i := by
  unfold ps
  exact sum_congr rfl fun i _ => if_pos (f i).isLt

lemma energy_ps (f : Fin n → Fin n) (x : Vec n) (hx : ∑ i, x i = 0) :
    form f x x = ∑ j ∈ range n, 2 * ps f x j ^ 2 := by
  have atcut (k : Fin n) : ∑ i, left f k i * x i = -ps f x (k.val+1) := by
    have aux (i : Fin n) : left f k i * x i =
        x i - (if (f i).val < k.val+1 then x i else 0) := by
      unfold left
      split_ifs <;> simp <;> omega
    simp only [aux, sum_sub_distrib, hx, zero_sub, ps]
  rw [cuts f x hx]
  simp_rw [atcut, neg_sq]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2*ps f x (j+1)^2)]
  have h := (sum_range_succ' (fun j => 2*ps f x j^2) n).symm.trans
    (sum_range_succ (fun j => 2*ps f x j^2) n)
  have left0 : ps f x 0 = 0 := by simp [ps]
  simpa [left0,ps_total,hx] using h

private lemma split_square (m : ℕ) :
    3 * ((∑ i ∈ range m, 2*(i:ℤ)^2) +
      ∑ i ∈ range m, 2*((m:ℤ)-i)^2) = 2*(m:ℤ)*(2*(m:ℤ)^2+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ (fun i => 2*(i:ℤ)^2),
      sum_range_succ' (fun i => 2*((↑(m+1):ℤ)-i)^2)]
    push_cast
    simp_rw [show ∀ j : ℕ, (m:ℤ)+1-(j+1)=(m:ℤ)-j from fun j => by ring]
    linarith

/-- The contribution when the chosen signs agree with the two halves. -/
theorem aligned_energy {f : Fin n → Fin n} (hf : Function.Bijective f)
    (hn : n = 2*m) :
    6 * form f (half m f) (half m f) = (n:ℤ)*((n:ℤ)^2+2) := by
  rw [energy_ps f _ (center_half hf hn)]
  have e : (∑ j ∈ range n, 2 * ps f (half m f) j ^ 2) =
      (∑ j ∈ range m, 2*(j:ℤ)^2) + ∑ j ∈ range m, 2*((m:ℤ)-j)^2 := by
    conv_lhs => arg 1; rw [show n = m+m by omega]
    rw [sum_range_add]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [ps_half hf hn (by omega), if_pos (by omega)]
    · refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have h : ps f (half m f) (m+j) = (m:ℤ)-j := by
        rw [ps_half hf hn (by omega)]
        split <;> omega
      rw [h]
  rw [e]
  have em : (n:ℤ)=2*m := by omega
  rw [em]
  linarith [split_square m]

lemma energy_neg (f : Fin n → Fin n) (x : Vec n) :
    form f (-x) (-x) = form f x x := by
  simp [expand]

private def parityFloor (i : ℕ) : ℤ := 2*((i:ℤ)%2)

private lemma floor_total (m : ℕ) :
    (∑ i ∈ range (2*m), parityFloor i) = 2*(m:ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih]
    unfold parityFloor
    omega

private lemma sign_cut {f : Fin n → Fin n} (hf : Function.Bijective f)
    {x : Vec n} (hs : ∀ i, x i = 1 ∨ x i = -1) (j : ℕ) (hj : j ≤ n) :
    parityFloor j ≤ 2 * ps f x j ^ 2 := by
  have e (i : Fin n) : (if (f i).val < j then x i else 0) % 2 =
      if (f i).val < j then (1:ℤ) else 0 := by
    rcases hs i with h|h <;> rw [h] <;> split <;> decide
  have par : ps f x j % 2 = (j:ℤ)%2 := by
    unfold ps
    rw [sum_int_mod]
    simp_rw [e, before_card hf j hj]
  unfold parityFloor
  rcases Int.emod_two_eq j with he|he
  · rw [he]; nlinarith [sq_nonneg (ps f x j)]
  · have h : (ps f x j) ≤ -1 ∨ 1 ≤ ps f x j := by omega
    rcases h with h|h <;> rw [he] <;> nlinarith

/-- Unmarked symbols cost at least n, with vanishing even prefixes at equality. -/
theorem sign_energy {f : Fin n → Fin n} (hf : Function.Bijective f)
    (hn : n = 2*m) {x : Vec n} (hx : ∑ i, x i = 0)
    (hs : ∀ i, x i = 1 ∨ x i = -1) :
    (n:ℤ) ≤ form f x x ∧
    (form f x x = n → ∀ j : ℕ, j ≤ n → j%2 = 0 → ps f x j = 0) := by
  have base : (∑ i ∈ range n, parityFloor i) = (n:ℤ) := by
    rw [hn, floor_total]; push_cast; rfl
  have lo (i : ℕ) (hi : i ∈ range n) := sign_cut hf hs i (mem_range.mp hi).le
  rw [energy_ps f x hx]
  refine ⟨base.symm.le.trans (sum_le_sum lo), ?_⟩
  intro hu j hj he
  by_cases h : j = n
  · rw [h, ps_total, hx]
  by_contra hnz
  have strict : parityFloor j < 2 * ps f x j ^ 2 := by
    unfold parityFloor
    have he' : (j:ℤ)%2 = 0 := by omega
    rw [he']
    nlinarith [sq_pos_of_ne_zero hnz]
  have bad := sum_lt_sum lo ⟨j,mem_range.mpr (by omega),strict⟩
  exact (lt_irrefl (n:ℤ)) (by simpa only [base, hu] using bad)

end Balance.Frame
