import Restrict

/-!
# Comparing the ordinary distances of squares of different orders

The maps of row indices, symbols and cuts are arbitrary injections.
Only the rows in the comparison are sorted, and only for one unused
column of the larger position table. The two sides of an individual
matched cut may be interchanged.
-/
namespace Balance.Growth
open Frame Finset Restrict
variable {n N d m : ℕ}

/-- The choices in a comparison. The last cut is allowed and has
empty right side. The injection on symbols need not be surjective. -/
structure Match (n N d : ℕ) where
  a : Fin d ↪ Fin n
  b : Fin d ↪ Fin N
  cols : Fin n ↪ Fin N
  levels : Fin n → Fin n ↪ Fin N
  rev : Fin n → Fin n → Bool

variable (P : Layout n) (Q : Layout N) (M : Match n N d)

def upperBit (s k : Fin n) (i : Fin d) : ℤ :=
  let t := left (coords Q (M.cols s)) (M.levels s k) (M.b i)
  if M.rev s k then 1-t else t

def mismatches (s k : Fin n) : ℤ :=
  ∑ i, |left (coords P s) k (M.a i) - upperBit Q M s k i|

def cost : ℤ := ∑ s, ∑ k, (mismatches P Q M s k)^2

private lemma bounded (x : Vec d) (hs : ∀ i, x i = 1 ∨ x i = -1)
    (v : Vec d) : |∑ i, v i*x i| ≤ ∑ i, |v i| := by
  have e (i : Fin d) : |v i*x i| = |v i| := by
    rcases hs i with hi|hi <;> simp [hi]
  have h := sum_le_sum (s := univ) fun i _ => le_abs_self (v i*x i)
  have l := sum_le_sum (s := univ) fun i _ => neg_le_abs (v i*x i)
  simp only [e, sum_neg_distrib] at h l
  rw [abs_eq_max_neg]
  exact max_le h l

private lemma test (x : Vec d) (hx : ∑ i, x i = 0)
    (hs : ∀ i, x i = 1 ∨ x i = -1) (s k : Fin n) :
    let y := if M.rev s k then -(signedCut Q M.b x (M.cols s) (M.levels s k))
      else signedCut Q M.b x (M.cols s) (M.levels s k)
    |signedCut P M.a x s k - y| ≤ mismatches P Q M s k := by
  have e := bounded x hs (fun i => left (coords P s) k (M.a i) - upperBit Q M s k i)
  unfold mismatches signedCut
  dsimp only
  cases h : M.rev s k <;>
    simpa only [upperBit, h, Bool.false_eq_true, if_false, if_true, sub_mul, one_mul,
      sum_sub_distrib, hx, zero_sub] using e

private lemma change (x y z r t : ℤ) (hr : 0 ≤ r) (ht : r ≤ t)
    (he : |x-y| ≤ z) :
    r*(t-r)*(2*x^2) ≤ t*(t-r)*(2*y^2) + (2*r*t)*z^2 := by
  rw [abs_eq_max_neg, max_le_iff] at he
  have sq : (x-y)^2 ≤ z^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr he.2)]
  have nz : 0 ≤ 2*r*t := mul_nonneg (mul_nonneg (by decide) hr) (hr.trans ht)
  linarith [sq_nonneg (r*x-t*y),mul_le_mul_of_nonneg_left sq nz]

private lemma compare_column (x : Vec d) (hx : ∑ i, x i = 0)
    (hs : ∀ i, x i = 1 ∨ x i = -1) (r t : ℤ) (hr : 0 ≤ r) (ht : r ≤ t)
    (s : Fin n) :
    r*(t-r)*columnEnergy P M.a x s ≤
    t*(t-r)*columnEnergy Q M.b x (M.cols s) + 2*r*t*∑ k, mismatches P Q M s k ^ 2 := by
  let new := fun j => 2*signedCut Q M.b x (M.cols s) j ^ 2
  have e (k : Fin n) :
      r*(t-r)*(2*signedCut P M.a x s k ^ 2) ≤
      t*(t-r)*new (M.levels s k) + 2*r*t*mismatches P Q M s k ^ 2 := by
    have h := change _ _ _ r t hr ht (test P Q M x hx hs s k)
    unfold new
    cases v : M.rev s k <;> simpa only [v, Bool.false_eq_true, if_false, if_true, neg_sq] using h
  have h := sum_le_sum (s := univ) fun k _ => e k
  simp only [sum_add_distrib, ← mul_sum] at h
  have grow := selected_le (M.levels s) new (by
    intro j; exact mul_nonneg (by decide) (sq_nonneg _))
  have up := mul_le_mul_of_nonneg_left grow
    (mul_nonneg (hr.trans ht) (sub_nonneg.mpr ht))
  have final := h.trans (add_le_add up le_rfl)
  simpa only [new, columnEnergy, ← mul_sum] using final

private lemma unused (x : Vec d) (w : Fin N) (hw : ∀ s, M.cols s ≠ w) :
    (∑ s, columnEnergy Q M.b x (M.cols s)) + columnEnergy Q M.b x w ≤
      energy Q M.b x := by
  let S := univ.map M.cols
  have out : w ∉ S := by
    intro h
    obtain ⟨s,_,hs⟩ := mem_map.mp h
    exact hw s hs
  rw [← sum_map, add_comm, ← sum_insert out]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ =>
    column_nonneg Q M.b x s

/-- Integral bound for the cost of matching the cuts. Here P.triple
and Q.triple are three times the unordered imbalances. -/
theorem comparison (w : Fin N) (hw : ∀ s, M.cols s ≠ w)
    (sort : StrictMono fun i => Q.pos (M.b i) w) (hd : d = 2*m)
    (r t : ℤ) (hr : 0 ≤ r) (ht : r ≤ t) :
    r*(t-r)*(2*(n:ℤ)*(n+1)*d - 4*P.triple) +
      t*(t-r)*((d:ℤ)*((d:ℤ)^2+2)) ≤
    t*(t-r)*(2*(N:ℤ)*(N+1)*d + 4*Q.triple) + 12*r*t*cost P Q M := by
  let x : Vec d := half m id
  have hx : ∑ i, x i = 0 := center_half Function.bijective_id hd
  have hs : ∀ i, x i = 1 ∨ x i = -1 := signs m id
  have a := (bracket P M.a x hx hs).1
  have b := (bracket Q M.b x hx hs).2
  have z := aligned Q M.b w sort hd
  have e := sum_le_sum (s := univ) fun s _ => compare_column P Q M x hx hs r t hr ht s
  simp only [sum_add_distrib, ← mul_sum] at e
  have u := unused Q M x w hw
  have nr := mul_nonneg hr (sub_nonneg.mpr ht)
  have nt := mul_nonneg (hr.trans ht) (sub_nonneg.mpr ht)
  have yp := mul_le_mul_of_nonneg_left a nr
  have yq := mul_le_mul_of_nonneg_left b nt
  have yu := mul_le_mul_of_nonneg_left u nt
  have yz := mul_le_mul_of_nonneg_left z nt
  unfold energy at yp yq yu
  unfold cost
  unfold x at yp yq yu e
  linarith

/-- Numerical consequence at the first order outside the verified range.
For a perfectly balanced source of order 87, even matching only 86 rows
requires a large total squared cut discrepancy to reach equality at 88. -/
theorem obstruction88 {A : Layout 87} {B : Layout 88} (M : Match 87 88 86)
    (w : Fin 88) (hw : ∀ s, M.cols s ≠ w) (sort : StrictMono fun i => B.pos (M.b i) w)
    (ha : A.triple = 0) (hb : B.triple = 10208) :
    6558 ≤ cost A B M := by
  have h := comparison A B M w hw sort (m := 43) rfl 34 45 (by decide) (by decide)
  rw [ha,hb] at h
  norm_num at h
  omega

/-- With the smaller cost bound arising from an ordinary one-point
extension of an order-87 perfectly balanced square, obtain an explicit
lower bound on the new imbalance. -/
theorem large88 {A : Layout 87} {B : Layout 88} (M : Match 87 88 86)
    (w : Fin 88) (hw : ∀ s, M.cols s ≠ w) (sort : StrictMono fun i => B.pos (M.b i) w)
    (ha : A.triple = 0) (hc : cost A B M ≤ 3741) :
    41144 ≤ B.triple := by
  have h := comparison A B M w hw sort (m := 43) rfl 22 27 (by decide) (by decide)
  rw [ha] at h
  norm_num at h
  omega

end Balance.Growth
