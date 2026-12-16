import Shift

/-!
# Inserting ranks in a permutation distance

The set T consists of the added sites. At first their ranks are below
all old ranks. Height a(j) inserts j after that many old ranks.
A permutation of the positions describes the directed edges. In
particular it may be a cyclic shift.
-/
namespace Balance.Insert
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mark (T : Finset ι) (F a : ι → ℤ) (j x : ι) : ℤ :=
  if x ∉ T ∧ F x < a j then 1 else 0

/-- Number of added ranks above an old rank, set to zero on T. -/
def above (T : Finset ι) (F a : ι → ℤ) (x : ι) : ℤ :=
  ∑ j ∈ T, mark T F a j x

def initial (T : Finset ι) (F k : ι → ℤ) (x : ι) : ℤ :=
  if x ∈ T then k x else F x + T.card

def inserted (T : Finset ι) (F a k : ι → ℤ) (x : ι) : ℤ :=
  if x ∈ T then a x + k x else F x + T.card - above T F a x

def both (T : Finset ι) (F a : ι → ℤ) (x y : ι) : ℤ :=
  ∑ j ∈ T, mark T F a j x * mark T F a j y

def charge (T : Finset ι) (F a : ι → ℤ) (x : ι) : ℤ :=
  above T F a x - if x ∈ T then a x else 0

def correction (T : Finset ι) (F a k : ι → ℤ) (x y : ι) : ℤ :=
  if x ∈ T then
    max 0 (inserted T F a k x - inserted T F a k y) - above T F a y
  else 0

def edgeSum (σ : Equiv.Perm ι) (f : ι → ℤ) : ℤ :=
  ∑ x, |f x - f (σ x)|

omit [Fintype ι] in
lemma no_mark (T : Finset ι) (F a : ι → ℤ) {x : ι} (hx : x ∈ T) :
    above T F a x = 0 := by
  simp [above,mark,hx]

omit [Fintype ι] in
lemma ordered (T : Finset ι) (F a : ι → ℤ) {x y : ι}
    (hx : x ∉ T) (hy : y ∉ T) (h : F x ≤ F y) :
    above T F a y ≤ above T F a x ∧ both T F a x y = above T F a y := by
  constructor
  · apply sum_le_sum
    intro j _
    simp only [mark,hx,hy,not_false_eq_true,true_and]
    split_ifs <;> omega
  · apply sum_congr rfl
    intro j _
    simp only [mark,hx,hy,not_false_eq_true,true_and]
    split_ifs <;> simp
    omega

omit [Fintype ι] in
lemma edge (T : Finset ι) (F a k : ι → ℤ) {x y : ι}
    (sep : ∀ i ∈ T, ∀ j ∉ T, k i ≤ F j + T.card)
    (isolated : x ∈ T → y ∉ T) :
    |inserted T F a k x - inserted T F a k y| -
      |initial T F k x - initial T F k y| =
    charge T F a x + charge T F a y +
      2 * (correction T F a k x y + correction T F a k y x - both T F a x y) := by
  by_cases hx : x ∈ T
  · have hy := isolated hx
    have eq : both T F a x y = 0 := by simp [both,mark,hx]
    have := sep x hx y hy
    simp only [correction,charge,inserted,initial,if_pos hx,if_neg hy,no_mark T F a hx,eq,
      abs_eq_max_neg]
    omega
  by_cases hy : y ∈ T
  · have eq : both T F a x y = 0 := by simp [both,mark,hy]
    have := sep y hy x hx
    simp only [correction,charge,inserted,initial,if_pos hy,if_neg hx,no_mark T F a hy,eq,
      abs_eq_max_neg]
    omega
  simp only [correction,charge,inserted,initial,if_neg hx,if_neg hy,abs_eq_max_neg]
  rcases le_total (F x) (F y) with h|h
  · obtain ⟨m,v⟩ := ordered T F a hx hy h
    omega
  · obtain ⟨m,v⟩ := ordered T F a hy hx h
    have e : both T F a x y = both T F a y x := by
      unfold both
      exact sum_congr rfl (fun j _ => mul_comm _ _)
    omega

lemma charge_zero (T : Finset ι) (F a : ι → ℤ)
    (below : ∀ j ∈ T, ∑ x, mark T F a j x = a j) :
    ∑ x, charge T F a x = 0 := by
  unfold charge above
  rw [sum_sub_distrib,sum_comm,← sum_filter]
  have e : univ.filter (fun x => x ∈ T) = T := by ext; simp
  rw [e, sub_eq_zero]
  exact sum_congr rfl below

/-- Exact insertion formula, including both incidences of every added site.
    The term 'both' counts every inserted height crossed by neither endpoint
    when both old ranks lie below that height. -/
theorem identity (T : Finset ι) (F a k : ι → ℤ) (σ : Equiv.Perm ι)
    (sep : ∀ i ∈ T, ∀ j ∉ T, k i ≤ F j + T.card)
    (isolated : ∀ x ∈ T, σ x ∉ T)
    (below : ∀ j ∈ T, ∑ x, mark T F a j x = a j) :
    edgeSum σ (inserted T F a k) - edgeSum σ (initial T F k) =
    2 * ∑ x, (correction T F a k x (σ x) + correction T F a k (σ x) x -
      both T F a x (σ x)) := by
  unfold edgeSum
  rw [← sum_sub_distrib, mul_sum]
  have he (x : ι) (_h : x ∈ univ) :=
    edge T F a k (x := x) (y := σ x) sep (isolated x)
  rw [sum_congr rfl he, sum_add_distrib, sum_add_distrib,
    Equiv.sum_comp σ (charge T F a), charge_zero T F a below, zero_add, zero_add]

end Balance.Insert
