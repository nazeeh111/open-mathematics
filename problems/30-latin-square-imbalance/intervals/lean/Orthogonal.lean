import Prefix

/-!
# Orthogonal halves in an attaining square

A selected family of symbols has orthogonal first-half sign vectors.
The column contrast of the selected family is centered using the row Latin
condition. This is essential for the exact lower bound on omitted symbols.
-/
namespace Balance.Frame
open Finset
variable {n m : ℕ}

/-- Indicator of a set of symbols, scaled by n and centered. -/
def centeredSet (S : Finset (Fin n)) : Vec n :=
  fun s => (if s ∈ S then (n : ℤ) else 0) - S.card

lemma centeredSet_norm (S : Finset (Fin n)) :
    normSq (centeredSet S) = (n:ℤ)*S.card*(n-S.card) := by
  have e (s : Fin n) : centeredSet S s ^ 2 =
      (if s ∈ S then (n:ℤ)^2 - 2*n*S.card else 0) + (S.card : ℤ)^2 := by
    unfold centeredSet
    split <;> ring
  unfold normSq
  simp_rw [e, sum_add_distrib, ← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin]
  ring

lemma prefix_zero (P : Layout n) (x : Vec n) (hx : ∑ i, x i = 0)
    (k : ℕ) (hk : k ≤ n) : ∑ s, prefixImage P x k s = 0 := by
  have e (s i : Fin n) : (if (coords P s i).val < k then x i else 0) =
      (if (P.pos i s).val < k then (1:ℤ) else 0) * x i := by
    unfold coords
    split <;> simp
  simp only [prefixImage, ps, e]
  rw [sum_comm]
  simp only [← sum_mul, before_card (P.pos _).bijective k hk, ← mul_sum, hx, mul_zero]

lemma half_ps (f : Fin n → Fin n) (x : Vec n) (hx : ∑ i, x i = 0) (m : ℕ) :
    2 * ps f x m = inner (half m f) x := by
  have e (i : Fin n) : half m f i * x i =
      2 * (if (f i).val < m then x i else 0) - x i := by
    unfold half
    split <;> ring
  simp only [ps, inner, e, sum_sub_distrib, ← mul_sum, hx, sub_zero]

private lemma cancel_six (n s d z : ℤ) (hn : 0 < n) (hs : 0 < s)
    (h : 16*z^6 ≤ ((n-1)*(n+4))^2 * (n*s*(n*s*d))^3)
    (hz : 2*z = n*n*s) :
    n^6 ≤ 4*((n-1)*(n+4))^2*d^3 := by
  apply le_of_mul_le_mul_right _ (pow_pos (mul_pos hn hs) 6)
  calc
    _ = (2*z)^6 := by rw [hz]; ring
    _ = 4 * (16*z^6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by decide : (0:ℤ) ≤ 4)
    _ = _ := by ring

/-- If a nonempty family of half-set signs is pairwise orthogonal, it must
omit at least (n^6 / (4 (n-1)^2 (n+4)^2))^(1/3) symbols. -/
theorem orthogonal_omissions (P : Layout n) (hn : n % 3 = 1) (hm : n = 2*m)
    (hw : P.window) (S : Finset (Fin n)) (hs : S.Nonempty)
    (ho : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      inner (half m (coords P s)) (half m (coords P t)) = 0) :
    (n:ℤ)^6 ≤ 4*(((n:ℤ)-1)*(n+4))^2*((n:ℤ)-S.card)^3 := by
  let u := fun s => half m (coords P s)
  let x : Vec n := fun i => ∑ s ∈ S, u s i
  have hu (s : Fin n) : (∑ i, u s i) = 0 := center_half (P.col s) hm
  have hx : (∑ i, x i) = 0 := by
    unfold x
    rw [sum_comm]
    exact sum_eq_zero fun s _ => hu s
  have h1 (s : Fin n) (h : s ∈ S) : inner (u s) x = n := by
    have e : inner (u s) x = ∑ t ∈ S, inner (u s) (u t) := by
      unfold inner x
      simp_rw [mul_sum]
      rw [sum_comm]
    rw [e, sum_eq_single_of_mem s h (fun t ht hne => ho s h t ht (Ne.symm hne))]
    simpa only [inner,normSq,sq] using norm_sign (signs m (coords P s))
  have h2 : normSq x = (n:ℤ)*S.card := by
    have e : normSq x = ∑ s ∈ S, inner (u s) x := by
      simp only [inner,normSq,sq]
      rw [sum_comm (s := S)]
      simp only [← sum_mul]
      rfl
    rw [e, sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_comm]
  have hz : 2 * inner (prefixImage P x m) (centeredSet S) = (n:ℤ)*n*S.card := by
    have e (s : Fin n) :
        prefixImage P x m s * centeredSet S s =
          (if s ∈ S then prefixImage P x m s * n else 0) -
          prefixImage P x m s * S.card := by
      unfold centeredSet
      split <;> ring
    have f (s : Fin n) (h : s ∈ S) : 2 * (prefixImage P x m s * n) = (n:ℤ)*n := by
      rw [← mul_assoc]
      exact congrArg (fun a : ℤ => a * n) ((half_ps (coords P s) x hx m).trans (h1 s h))
    unfold inner
    simp_rw [e]
    rw [sum_sub_distrib, ← sum_mul, prefix_zero P x hx m (by omega), zero_mul, sub_zero,
      ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum,
      sum_congr rfl f, sum_const, nsmul_eq_mul, mul_comm]
  have h := prefix_sixth P hn hw x (centeredSet S) hx m (by omega)
  rw [h2,centeredSet_norm] at h
  exact cancel_six _ _ _ _ (by omega) (by exact_mod_cast card_pos.mpr hs) h hz

/-- For order 88 at least 13 symbols lie outside every orthogonal family. -/
theorem orthogonal88 (P : Layout 88) (hw : P.window) (S : Finset (Fin 88))
    (ho : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      inner (half 44 (coords P s)) (half 44 (coords P t)) = 0) :
    S.card ≤ 75 := by
  by_contra! h
  have hcard : S.card ≤ 88 := by simpa using S.card_le_univ
  have h1 := orthogonal_omissions P (by decide) (by decide : 88 = 2*44) hw S
    (card_pos.mp (by omega)) ho
  have h2 := pow_le_pow_left₀ (by omega : 0 ≤ (88:ℤ)-S.card)
    (by omega : (88:ℤ)-S.card ≤ 12) 3
  norm_num at h1 h2
  linarith

end Balance.Frame
