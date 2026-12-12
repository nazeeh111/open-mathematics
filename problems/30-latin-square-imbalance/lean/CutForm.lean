import Equality

/-!
# A quadratic inequality for arbitrary Latin position tables

For integral vectors of sum zero the negative of the ordinary
distance matrix is positive semidefinite. The code uses the
integer cut formula, with no division and no choice of a group.
-/

namespace Balance.Frame
open Finset
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℤ

def inner (x y : Vec n) : ℤ := ∑ i, x i * y i
def normSq (x : Vec n) : ℤ := ∑ i, x i ^ 2

def left (f : Fin n → Fin n) (k : Fin n) (i : Fin n) : ℤ :=
  if k < f i then 1 else 0

lemma left_count (f : Fin n → Fin n) (i : Fin n) :
    (∑ k, left f k i) = (f i).val := by
  unfold left
  simp_rw [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < (f i).val then (1 : ℤ) else 0), ← sum_filter]
  have e : (range n).filter (fun k => k < (f i).val) = range (f i).val := by
    ext j
    simp only [mem_range, mem_filter]
    have := (f i).isLt
    omega
  rw [e]
  simp

def sep (f : Fin n → Fin n) (i j : Fin n) := |((f i).val : ℤ) - (f j).val|

lemma cut_sep (f : Fin n → Fin n) (i j : Fin n) :
    sep f i j = ∑ k, (left f k i + left f k j - 2 * (left f k i * left f k j)) := by
  have h (k : Fin n) :
      left f k i * left f k j = if f i ≤ f j then left f k i else left f k j := by
    unfold left
    split_ifs <;> norm_num <;> omega
  simp_rw [h]
  by_cases h' : f i ≤ f j
  · simp only [h', if_true, sum_sub_distrib, sum_add_distrib, ← mul_sum, left_count, sep]
    rw [Fin.le_def] at h'
    rw [abs_eq_max_neg]
    omega
  · simp only [h', if_false, sum_sub_distrib, sum_add_distrib, ← mul_sum, left_count, sep]
    rw [Fin.le_def] at h'
    rw [abs_eq_max_neg]
    omega

def action (f : Fin n → Fin n) (v : Vec n) : Vec n :=
  fun i => ∑ j, -(sep f i j) * v j

def form (f : Fin n → Fin n) (x y : Vec n) : ℤ := inner x (action f y)

lemma expand (f : Fin n → Fin n) (x y : Vec n) :
    form f x y = ∑ i, ∑ j, -(sep f i j) * x i * y j := by
  unfold form inner action
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma symmetric (f : Fin n → Fin n) (x y : Vec n) : form f x y = form f y x := by
  rw [expand, expand, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold sep
  rw [abs_sub_comm]
  ring

private lemma cut_part (x a : Vec n) (hx : ∑ i, x i = 0) :
    (∑ i, ∑ j, -(a i + a j - 2 * (a i*a j)) * x i * x j) =
      2 * (∑ i, a i * x i)^2 := by
  have h (i j : Fin n) :
      -(a i + a j - 2 * (a i*a j)) * x i * x j =
      2*((a i*x i)*(a j*x j)) - (a i*x i)*x j - x i*(a j*x j) := by ring
  simp_rw [h]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, hx]
  ring

/-- Cut expansion of the contribution of a single symbol. -/
theorem cuts (f : Fin n → Fin n) (x : Vec n) (hx : ∑ i, x i = 0) :
    form f x x = ∑ k, 2 * (∑ i, left f k i * x i)^2 := by
  rw [expand]
  simp_rw [cut_sep]
  simp only [← sum_neg_distrib, sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => cut_part x (left f k) hx

lemma positive (f : Fin n → Fin n) (x : Vec n) (hx : ∑ i, x i = 0) :
    0 ≤ form f x x := by
  rw [cuts f x hx]
  exact sum_nonneg fun _ _ => mul_nonneg (by decide) (sq_nonneg _)

/-- Apply positivity to the difference of the test vectors. -/
lemma compare (f : Fin n → Fin n) (x v : Vec n) (L : ℤ)
    (hx : ∑ i, x i = 0) (hv : ∑ i, v i = 0) :
    2*L*form f x v ≤ form f x x + L^2 * form f v v := by
  let z := fun i : Fin n => x i - L*v i
  have hz : ∑ i, z i = 0 := by
    simp only [z, sum_sub_distrib, ← mul_sum, hx, hv, mul_zero, sub_self]
  have eq : form f z z = form f x x + L^2*form f v v - L*form f x v - L*form f v x := by
    simp only [expand, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold z; ring
  rw [symmetric f v x] at eq
  linarith [positive f z hz]


/-- Total weight at ranks at least k. -/
def remaining (f : Fin n → Fin n) (x : Vec n) (k : ℕ) : ℤ :=
  ∑ i, if k ≤ (f i).val then x i else 0

lemma consecutive {f : Fin n → Fin n} (hf : Function.Injective f) (x : Vec n)
    (i : Fin n) :
    x i = remaining f x (f i).val - remaining f x ((f i).val+1) := by
  unfold remaining
  rw [← sum_sub_distrib]
  have e (j : Fin n) :
      (if (f i).val ≤ (f j).val then x j else 0) -
      (if (f i).val+1 ≤ (f j).val then x j else 0) =
      if i = j then x j else 0 := by
    by_cases hij : i = j
    · subst j; simp
    have hne : (f i).val ≠ (f j).val := fun he => hij (hf (Fin.ext he))
    rw [if_neg hij]
    split_ifs <;> omega
  simp_rw [e]
  simp

/-- No unmarked symbol has energy smaller than half the squared norm. -/
theorem coercive {f : Fin n → Fin n} (hf : Function.Bijective f)
    (x : Vec n) (hx : ∑ i, x i = 0) :
    normSq x ≤ 2*form f x x := by
  let p := remaining f x
  have e₀ : p 0 = 0 := by simp [p, remaining, hx]
  have e₁ : p n = 0 := by
    unfold p remaining
    exact sum_eq_zero fun i _ => if_neg (not_le.mpr (f i).isLt)
  have same : (∑ k ∈ range n, (p k)^2) = ∑ k ∈ range n, (p (k+1))^2 := by
    have h := (sum_range_succ (fun k => (p k)^2) n).symm.trans
      (sum_range_succ' (fun k => (p k)^2) n)
    simpa only [e₀,e₁,zero_pow (by decide : 2 ≠ 0), add_zero] using h
  have fs : form f x x = 2*(∑ k ∈ range n, (p (k+1))^2) := by
    rw [cuts f x hx, ← mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => (p (k+1))^2) n]
    have e (k i : Fin n) : left f k i*x i =
        if k.val+1 ≤ (f i).val then x i else 0 := by
      unfold left
      split_ifs <;> simp <;> omega
    simp_rw [e]
    rfl
  have hs : normSq x = ∑ k ∈ range n, (p k-p (k+1))^2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (p k-p (k+1))^2) n]
    exact Fintype.sum_bijective _ hf (fun i => x i^2)
      (fun j => (p j.val-p (j.val+1))^2) fun i => congrArg (·^2) (consecutive hf.1 x i)
  rw [hs, fs]
  calc
    _ ≤ ∑ k ∈ range n, (2*(p k)^2 + 2*(p (k+1))^2) :=
      sum_le_sum fun i _ => by nlinarith [sq_nonneg (p i+p (i+1))]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, same]; ring


end Balance.Frame
