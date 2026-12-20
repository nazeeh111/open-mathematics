import Balance

/-! Internal distances and integer prefix counts, including the empty group. -/
namespace Balance.Phases
open Finset
variable {n : ℕ}

def mark (r k : ℕ) : ℤ := if r < k then 1 else 0

lemma mark_count (r n : ℕ) (h : r ≤ n) :
    ∑ k ∈ range (n+1), mark r k = (n : ℤ) - r := by
  have split (k : ℕ) : mark r k = 1 - (if k < r+1 then 1 else 0 : ℤ) := by
    unfold mark
    split <;> split <;> omega
  simp_rw [split]
  rw [sum_sub_distrib, ← sum_filter]
  have hset : (range (n+1)).filter (fun k => k < r+1) = range (r+1) := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [hset]
  simp

lemma cut_distance (r t : Fin n) :
    |(r.val : ℤ) - t.val| = ∑ k ∈ range (n+1),
      (mark r.val k + mark t.val k - 2 * (mark r.val k * mark t.val k)) := by
  have mul (k : ℕ) : mark r.val k * mark t.val k = mark (max r.val t.val) k := by
    unfold mark
    simp only [max_lt_iff]
    by_cases a : r.val < k <;> by_cases b : t.val < k <;> simp [a,b]
  simp_rw [mul]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,mark_count _ _ r.isLt.le,
      mark_count _ _ t.isLt.le,mark_count _ _ (max_le r.isLt.le t.isLt.le)]
  rw [abs_eq_max_neg]
  omega

variable (P : Layout n) (A : Finset (Fin n))

def count (s : Fin n) (k : ℕ) : ℤ :=
  ∑ i ∈ A, mark (P.pos i s).val k

def twiceWithin : ℤ := ∑ i ∈ A, ∑ j ∈ A, P.D i j

lemma counts (k : ℕ) (h : k ≤ n) : ∑ s, count P A s k = (A.card : ℤ)*k := by
  unfold count
  rw [sum_comm]
  have each (i : Fin n) : ∑ s, mark (P.pos i s).val k = (k : ℤ) := by
    rw [Equiv.sum_comp (P.pos i) (fun j => mark j.val k)]
    rw [Fin.sum_univ_eq_sum_range (fun j => mark j k)]
    unfold mark
    rw [← sum_filter]
    have eq : (range n).filter (fun j => j < k) = range k := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [eq]
    simp
  simp_rw [each]
  simp

private theorem grouped (b : Fin n → ℤ) :
    (∑ i ∈ A, ∑ j ∈ A, (b i + b j - 2 * (b i * b j))) =
      2 * (∑ i ∈ A, b i) * (A.card - (∑ i ∈ A, b i)) := by
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← sum_mul]
  ring

theorem within_cuts : twiceWithin P A = ∑ k ∈ range (n+1), ∑ s,
    2 * count P A s k * (A.card - count P A s k) := by
  unfold twiceWithin Layout.D
  simp_rw [cut_distance]
  rw [sum_comm (s := range (n+1))]
  -- Rearrange the four finite sums in two stages.
  simp_rw [sum_comm (s := A) (t := univ)]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [sum_comm (s := A) (t := range (n+1))]
  exact sum_congr rfl fun k _ => grouped A (fun i => mark (P.pos i s).val k)

def variance : ℤ :=
  ∑ k ∈ range (n+1), ∑ s, ((n : ℤ) * count P A s k - A.card*k)^2

private lemma slice_square (k : ℕ) (hk : k ≤ n) :
    (n : ℤ)^2 * (∑ s, 2 * count P A s k * (A.card - count P A s k)) +
      2 * (∑ s, ((n : ℤ) * count P A s k - A.card*k)^2) =
      2 * A.card^2 * (n : ℤ) * k * (n-k : ℤ) := by
  have term (s : Fin n) :
      (n : ℤ)^2 * (2 * count P A s k * (A.card - count P A s k)) +
      2 * ((n : ℤ) * count P A s k - A.card*k)^2 =
      (2*n*A.card*((n : ℤ)-2*k)) * count P A s k + 2*(A.card : ℤ)^2*k^2 := by
    ring
  rw [mul_sum,mul_sum,← sum_add_distrib]
  simp_rw [term]
  rw [sum_add_distrib, ← mul_sum, counts P A k hk, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem triangular (m : ℕ) :
    6 * (∑ k ∈ range (m+1), (k : ℤ) * (m-k : ℤ)) = (m : ℤ)^3-m ∧
    2 * (∑ k ∈ range (m+1), (k : ℤ)) = (m : ℤ)*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he (k : ℕ) : (k : ℤ)*((m.succ : ℤ)-k) = (k : ℤ)*(m-k : ℤ)+k := by
      push_cast
      ring
    rw [sum_range_succ,sum_range_succ (f := fun k => (k : ℤ))]
    simp_rw [he]
    rw [sum_add_distrib]
    push_cast
    constructor <;> linarith [ih.1,ih.2]

theorem prefix_identity :
    3*(n : ℤ)^2 * twiceWithin P A + 6 * variance P A =
      (A.card : ℤ)^2 * n^2 * ((n : ℤ)^2 - 1) := by
  have all := sum_congr (s₁ := range (n+1)) rfl
    (fun k hk => slice_square P A k (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← within_cuts] at all
  have h : (∑ k ∈ range (n+1), 2 * A.card^2 * (n : ℤ) * k * (n-k : ℤ)) =
      (2 * (A.card : ℤ)^2 * n) * (∑ k ∈ range (n+1), (k : ℤ) * (n-k : ℤ)) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [h] at all
  unfold variance
  have h' := congrArg (fun t : ℤ => (A.card : ℤ)^2*n*t) (triangular n).1
  dsimp only at h'
  linarith

end Balance.Phases
