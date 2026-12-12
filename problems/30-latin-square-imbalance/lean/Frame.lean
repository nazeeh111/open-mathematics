import CutForm

/-!
# Test vectors at two symbols of an attaining square

This is the integral version of the second inequality in the dual
lemma. Centering of the response is a hypothesis. It holds in the
paper by antisymmetry of the two position profiles.
-/

namespace Balance.Frame
open Finset
variable {n : ℕ} (P : Layout n)

def coords (s : Fin n) : Fin n → Fin n := fun r => P.pos r s
def extra (i j : Fin n) : ℤ := P.D i j - low n + if i = j then low n else 0
def degree2 (n : ℕ) : ℤ := 2*(((n : ℤ)-1)/3)

lemma extra_symm (i j : Fin n) : extra P i j = extra P j i := by
  unfold extra
  by_cases h : i = j
  · subst j; rfl
  · simp [h, Ne.symm h, P.symmetric i j]

lemma extra_nonneg (hw : P.window) (i j : Fin n) : 0 ≤ extra P i j := by
  unfold extra
  by_cases h : i = j
  · subst j; simp
  · rw [if_neg h]
    rcases hw i j h with e|e <;> omega

lemma extra_total (hn : n % 3 = 1) (i : Fin n) :
    (∑ j, extra P i j) = degree2 n := by
  have h := (low_arith hn).1
  have he : 3*degree2 n = 2*((n:ℤ)-1) := by unfold degree2; omega
  simp [extra, sum_add_distrib, sum_sub_distrib]
  linarith [P.row_total i, congrArg (fun t : ℤ => t*(n:ℤ)) h]

lemma all_forms (x : Vec n) :
    (∑ s, form (coords P s) x x) = ∑ i, ∑ j, -(P.D i j)*x i*x j := by
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Layout.D, ← sum_neg_distrib, sum_mul]
  rfl

lemma frame_bound (hn : n % 3 = 1) (hw : P.window) (x : Vec n)
    (hx : ∑ i, x i = 0) :
    (∑ s, form (coords P s) x x) ≤ (low n + degree2 n) * normSq x := by
  have pairwise (i j : Fin n) :
      2*(-(P.D i j) * x i * x j) ≤
        (-2*low n*x i)*x j + (if i=j then 2*low n*x i^2 else 0) +
        extra P i j*x i^2 + extra P j i*x j^2 := by
    have h := mul_nonneg (extra_nonneg P hw i j) (sq_nonneg (x i+x j))
    rw [extra_symm P j i]
    unfold extra at h ⊢
    by_cases he : i = j
    · subst j; simp only [if_true, P.diag]; linarith
    · simp only [if_neg he] at h ⊢; linarith
  have eq : (∑ i, ∑ j, extra P i j*x i^2) = degree2 n * normSq x := by
    simp only [← sum_mul, extra_total P hn, normSq, mul_sum]
  have eq' : (∑ i, ∑ j, extra P j i*x j^2) = degree2 n * normSq x :=
    sum_comm.trans eq
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pairwise i j
  simp only [sum_add_distrib, ← mul_sum, hx, mul_zero, sum_const_zero, eq, eq',
    sum_ite_eq, mem_univ, if_true] at h
  rw [all_forms]
  unfold normSq at *
  linarith

def response (s t : Fin n) (v z : Vec n) : Vec n :=
  fun i => action (coords P s) v i + action (coords P t) z i

theorem two_symbols (hn : n % 3 = 1) (hw : P.window) (s t : Fin n) (hst : s ≠ t)
    (v z : Vec n) (hv : ∑ i, v i = 0) (hz : ∑ i, z i = 0)
    (hx : ∑ i, response P s t v z i = 0) :
    2 * normSq (response P s t v z) ≤ (2 * (low n + degree2 n) - ((n:ℤ)-2)) *
      (form (coords P s) v v + form (coords P t) z z) := by
  let x := response P s t v z
  let L := 2 * (low n + degree2 n) - ((n:ℤ)-2)
  have hn' : 2 ≤ n := by
    have hs := s.isLt
    have ht := t.isLt
    have h : s.val ≠ t.val := fun e => hst (Fin.ext e)
    omega
  have hL : 0 < L := by
    have h := (low_arith hn).1
    have hp : 0 ≤ degree2 n := by unfold degree2; omega
    have h₂ : (2:ℤ) ≤ n := by omega
    unfold L
    nlinarith
  have pos (u : Fin n) : 0 ≤ 2*form (coords P u) x x - normSq x :=
    sub_nonneg.mpr (coercive (f := coords P u) (P.col u) x hx)
  have sel := sum_le_sum_of_subset_of_nonneg
    (show ({s,t} : Finset (Fin n)) ⊆ univ from subset_univ _)
    (fun b _ _ => pos b)
  simp only [sum_insert (by simp [hst] : s ∉ ({t} : Finset (Fin n))),
    sum_singleton, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, card_singleton, Nat.cast_one, one_mul] at sel
  have up : 2*(form (coords P s) x x + form (coords P t) x x) ≤ L * normSq x := by
    unfold L
    linarith [frame_bound P hn hw x hx]
  have id : form (coords P s) x v + form (coords P t) x z = normSq x := by
    unfold form inner normSq
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold x response
    ring
  let y := fun i => 2*x i
  have hy : ∑ i, y i = 0 := by
    change ∑ i, 2*x i = 0
    rw [← mul_sum, show ∑ i, x i = 0 from hx, mul_zero]
  have lin (f : Fin n → Fin n) (u : Vec n) : form f y u = 2 * form f x u := by
    unfold form inner y
    simp only [mul_assoc, ← mul_sum]
  have quad (f : Fin n → Fin n) : form f y y = 4 * form f x x := by
    rw [lin, symmetric, lin]
    ring
  have a := compare (coords P s) y v L hy hv
  have b' := compare (coords P t) y z L hy hz
  rw [lin, quad] at a b'
  apply le_of_mul_le_mul_left _ hL
  change L * (2 * normSq x) ≤ L * (L * _)
  linarith [congrArg (fun w => 4*L*w) id]

end Balance.Frame
