import HalfCuts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A bound for every initial interval of columns

The two test vectors are integral. The estimates are homogeneous, so scalar
denominators and square roots do not enter the statement or its proof.
-/
namespace Balance.Frame
open Finset
variable {n : ℕ}

lemma normSq_nonneg (x : Vec n) : 0 ≤ normSq x :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma cubic_step (x y C : ℤ) (hc : 0 ≤ C) (h : |y-x| ≤ C) :
    2*|y|^3 - 2*|x|^3 ≤ 3*C*(x^2+y^2) := by
  have h1 : |y| - |x| ≤ C := (abs_sub_abs_le_abs_sub y x).trans h
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ |x|^2 + |x| * |y| + |y|^2 by
    exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      (sq_nonneg _))
  have h3 := mul_nonneg hc (sq_nonneg (|x|-|y|))
  rw [← sq_abs x, ← sq_abs y]
  linarith only [h2,h3]

private lemma one_side (f : ℕ → ℤ) (C : ℤ) (hc : 0 ≤ C)
    (h : ∀ i < n, |f (i+1)-f i| ≤ C) :
    2*|f n|^3 - 2*|f 0|^3 ≤
      3*C * ∑ i ∈ range n, (f i ^ 2 + f (i+1) ^ 2) ∧
    2*|f 0|^3 - 2*|f n|^3 ≤
      3*C * ∑ i ∈ range n, (f i ^ 2 + f (i+1) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨p,q⟩ := ih (fun i hi => h i (by omega))
    have r := cubic_step (f n) (f (n+1)) C hc (h n (by omega))
    have s := cubic_step (f (n+1)) (f n) C hc (by rw [abs_sub_comm]; exact h n (by omega))
    rw [sum_range_succ]
    constructor <;> linarith

/-- A discrete interpolation estimate, with both endpoints fixed. -/
lemma tent (f : ℕ → ℤ) (C : ℤ) (hc : 0 ≤ C) (h₀ : f 0 = 0) (hn : f n = 0)
    (hd : ∀ i < n, |f (i+1)-f i| ≤ C) (k : ℕ) (hk : k ≤ n) :
    4*|f k|^3 ≤ 6*C * ∑ i ∈ range n, f i ^ 2 := by
  have l := (one_side (n := k) f C hc (fun i hi => hd i (by omega))).1
  have r := (one_side (n := n-k) (fun i => f (k+i)) C hc
    (fun i hi => by simp only [← Nat.add_assoc]; exact hd (k+i) (by omega))).2
  simp only [Nat.add_zero, Nat.add_sub_of_le hk, hn, h₀, abs_zero, zero_pow (by decide : 3 ≠ 0),
    mul_zero, sub_zero, ← Nat.add_assoc] at l r
  have join := sum_range_add (fun i => f i ^ 2 + f (i+1) ^ 2) k (n-k)
  rw [Nat.add_sub_of_le hk] at join
  have shift := (sum_range_succ' (fun i => f i ^ 2) n).symm.trans
    (sum_range_succ (fun i => f i ^ 2) n)
  simp only [h₀, hn, zero_pow (by decide : 2 ≠ 0), add_zero] at shift
  have he : (∑ i ∈ range n, (f i ^ 2 + f (i+1) ^ 2)) =
      2 * ∑ i ∈ range n, f i ^ 2 := by rw [sum_add_distrib, shift]; ring
  rw [he] at join
  linarith only [l, r, congrArg (fun t => 3*C*t) join]

/-- Sum of row weights among the first k positions of each symbol. -/
def prefixImage (P : Layout n) (x : Vec n) (k : ℕ) : Vec n :=
  fun s => ps (coords P s) x k

private lemma slice (P : Layout n) (i : Fin n) :
    Function.Bijective (fun s => (Equiv.ofBijective (coords P s) (P.col s)).symm i) := by
  apply Finite.injective_iff_bijective.mp
  intro s t he
  dsimp only at he
  let r := (Equiv.ofBijective (coords P s) (P.col s)).symm i
  apply (P.pos r).injective
  have e (u : Fin n) : P.pos ((Equiv.ofBijective (coords P u) (P.col u)).symm i) u = i :=
    (Equiv.ofBijective (coords P u) (P.col u)).apply_symm_apply i
  exact (e s).trans (by unfold r; rw [he]; exact (e t).symm)

lemma prefix_step (P : Layout n) (x y : Vec n) (i : ℕ) (hi : i < n) :
    (inner (prefixImage P x (i+1)) y - inner (prefixImage P x i) y)^2 ≤ normSq x * normSq y := by
  let j : Fin n := ⟨i,hi⟩
  let r := fun s => (Equiv.ofBijective (coords P s) (P.col s)).symm j
  have h (s : Fin n) : prefixImage P x (i+1) s - prefixImage P x i s = x (r s) := by
    have hr : coords P s (r s) = j := (Equiv.ofBijective (coords P s) (P.col s)).apply_symm_apply j
    unfold prefixImage ps
    rw [← sum_sub_distrib]
    have eq (u : Fin n) :
        (if (coords P s u).val < i+1 then x u else 0) -
          (if (coords P s u).val < i then x u else 0) = if u = r s then x u else 0 := by
      by_cases he : u = r s
      · simp [he, hr, j]
      · have ne : (coords P s u).val ≠ i := fun e =>
          he ((P.col s).injective ((show coords P s u = j from Fin.ext e).trans hr.symm))
        rw [if_neg he]
        split_ifs <;> omega
    simp_rw [eq]
    simp
  unfold inner normSq
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul,h]
  have H := sum_mul_sq_le_sq_mul_sq univ (fun s => x (r s)) y
  have R : ∑ s, x (r s)^2 = ∑ u, x u ^ 2 :=
    Fintype.sum_bijective r (slice P j) _ _ (fun _ => rfl)
  rwa [R] at H

lemma prefix_total (P : Layout n) (hn : n % 3 = 1) (hw : P.window)
    (x y : Vec n) (hx : ∑ i, x i = 0) :
    2 * (∑ j ∈ range n, (inner (prefixImage P x j) y)^2) ≤
      (low n + degree2 n) * (normSq x * normSq y) := by
  have h := frame_bound P hn hw x hx
  simp_rw [energy_ps _ _ hx] at h
  rw [sum_comm] at h
  have hy := mul_le_mul_of_nonneg_right h (normSq_nonneg y)
  calc
    _ ≤ 2 * ∑ j ∈ range n, normSq (prefixImage P x j) * normSq y := by
      apply mul_le_mul_of_nonneg_left _ (by decide)
      exact sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq univ (prefixImage P x j) y
    _ = (∑ j ∈ range n, ∑ s, 2 * ps (coords P s) x j ^ 2) * normSq y := by
      simp only [normSq,prefixImage,← sum_mul,← mul_sum,mul_assoc]
    _ ≤ _ := by rw [← mul_assoc]; exact hy

/-- A homogeneous bound on the bilinear form of each prefix matrix. -/
theorem prefix_sixth (P : Layout n) (hn : n % 3 = 1) (hw : P.window)
    (x y : Vec n) (hx : ∑ i, x i = 0) (k : ℕ) (hk : k ≤ n) :
    16 * (inner (prefixImage P x k) y)^6 ≤
      (((n : ℤ)-1)*(n+4))^2 * (normSq x * normSq y)^3 := by
  let f := fun j => inner (prefixImage P x j) y
  have hb : (range n).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨t,ht,hm⟩ := exists_max_image (range n) (fun i => |f (i+1)-f i|) hb
  let C := |f (t+1)-f t|
  have hC : C^2 ≤ normSq x * normSq y := by
    unfold C
    rw [sq_abs]
    exact prefix_step P x y t (mem_range.mp ht)
  have h₀ : f 0 = 0 := by simp [f, inner, prefixImage, ps]
  have h₁ : f n = 0 := by simp [f, inner, prefixImage, ps_total, hx]
  have ha := tent f C (abs_nonneg _) h₀ h₁ (fun i hi => hm i (mem_range.mpr hi)) k hk
  have hc : 3*(low n+degree2 n)=((n : ℤ)-1)*(n+4) := by
    have hd : 3 * degree2 n = 2*((n:ℤ)-1) := by unfold degree2; omega
    linarith [(low_arith hn).1]
  have he := mul_le_mul_of_nonneg_left (prefix_total P hn hw x y hx)
    (show 0 ≤ 3*C from mul_nonneg (by decide) (abs_nonneg _))
  have hmain : 4*|f k|^3 ≤ ((n:ℤ)-1)*(n+4)*C*(normSq x*normSq y) := by
    rw [← hc]
    unfold f at ha ⊢
    linarith only [ha,he]
  have hpow := pow_le_pow_left₀
    (show 0 ≤ 4*|f k|^3 from mul_nonneg (by decide) (pow_nonneg (abs_nonneg _) _)) hmain 2
  have hd := mul_le_mul_of_nonneg_left hC
    (sq_nonneg (((n:ℤ)-1)*(n+4)*(normSq x*normSq y)))
  calc
    _ = (4*|f k|^3)^2 := by
      rw [mul_pow, ← pow_mul, show 3*2=2*3 from rfl, pow_mul, sq_abs]
      unfold f; ring
    _ ≤ _ := hpow
    _ = (((n:ℤ)-1)*(n+4)*(normSq x*normSq y))^2*C^2 := by ring
    _ ≤ _ := hd
    _ = _ := by ring

end Balance.Frame
