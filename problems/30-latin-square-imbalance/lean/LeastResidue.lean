import Fold
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! # A short multiple modulo a prime

Throughout the elementary estimate the modulus is n+1. Among the
first B positive multiples of c, choose one nearest zero. An injection
of a rectangle into the residues bounds its distance from zero.
-/

namespace Balance.Interval
open Finset
variable {n c B q : ℕ}

def value (n c x : ℕ) : ℕ := c*x % (n+1)
def near (n c x : ℕ) : ℕ := min (value n c x) (n+1-value n c x)

lemma value_le (n c x : ℕ) : value n c x ≤ n :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

lemma value_pos (hp : (n+1).Prime) (hc : 1 ≤ c) (hc' : c ≤ n)
    {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ n) : 0 < value n c x := by
  by_contra! h
  have e : n+1 ∣ c*x := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h)
  rcases hp.dvd_mul.mp e with d|d
  · have := Nat.le_of_dvd hc d; omega
  · have := Nat.le_of_dvd hx d; omega

lemma value_eq (n c x : ℕ) :
    (value n c x : ℤ) ≡ (c : ℤ)*x [ZMOD (↑(n+1 : ℕ) : ℤ)] := by
  rw [← Nat.cast_mul, Int.natCast_modEq_iff]
  exact Nat.mod_modEq _ _

lemma near_eq (n c x : ℕ) :
    (near n c x : ℤ) = Fold.radius (↑(n+1 : ℕ)) (c*x) := by
  unfold near Fold.radius
  rw [Nat.cast_min, Nat.cast_sub (by have := value_le n c x; omega)]
  unfold value
  rw [Int.natCast_emod, Nat.cast_mul]

lemma radius_abs {p : ℤ} (hp : 0 < p) (e : ℤ) : Fold.radius p e ≤ |e| := by
  have := Fold.r_range hp e
  rw [abs_eq_max_neg]
  by_cases big : p ≤ 2 * max e (-e)
  · omega
  by_cases nonneg : 0 ≤ e
  · unfold Fold.radius
    rw [Int.emod_eq_of_lt nonneg (by omega)]
    omega
  · have he : e ≡ p+e [ZMOD p] := by
      rw [Int.modEq_iff_dvd]
      simp
    rw [Fold.r_congr he]
    unfold Fold.radius
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- q has the least distance among the first B multiples. -/
structure Closest (n c B q : ℕ) : Prop where
  pos : 1 ≤ q
  le : q ≤ B
  nonzero : 0 < near n c q
  least : ∀ x : ℕ, 1 ≤ x → x ≤ B → near n c q ≤ near n c x

lemma choose_closest (hp : (n+1).Prime) (hc : 1 ≤ c) (hc' : c ≤ n)
    (hB : 0 < B) (hB' : B ≤ n) : ∃ q, Closest n c B q := by
  obtain ⟨q,hq,hmin⟩ := exists_min_image (Icc 1 B) (near n c)
    ⟨1, mem_Icc.mpr (by omega)⟩
  rw [mem_Icc] at hq
  refine ⟨q,hq.1,hq.2,?_,fun x h h' => hmin x (mem_Icc.mpr ⟨h,h'⟩)⟩
  have := value_pos hp hc hc' hq.1 (hq.2.trans hB')
  have := value_le n c q
  unfold near
  omega

namespace Closest
variable (h : Closest n c B q)
include h

lemma separate_pos {x y : ℕ} {e : ℤ} (hx : x ≤ B) (hy : y < x)
    (he : (c : ℤ)*x-c*y ≡ e [ZMOD (↑(n+1 : ℕ) : ℤ)]) : (near n c q : ℤ) ≤ |e| := by
  have ht := h.least (x-y) (by omega) (by omega)
  have hr : (near n c q : ℤ) ≤ near n c (x-y) := by exact_mod_cast ht
  rw [near_eq n c (x-y), Nat.cast_sub (by omega : y ≤ x), mul_sub, Fold.r_congr he] at hr
  exact hr.trans (radius_abs (by omega) e)

lemma separate {x y : ℕ} {e : ℤ} (hx : x ≤ B) (hy : y ≤ B) (hne : x ≠ y)
    (he : (c : ℤ)*x-c*y ≡ e [ZMOD (↑(n+1 : ℕ) : ℤ)]) : (near n c q : ℤ) ≤ |e| := by
  rcases lt_or_gt_of_ne hne with hxy|hxy
  · rw [← abs_neg]
    exact h.separate_pos hy hxy (by simpa only [neg_sub] using he.neg)
  exact h.separate_pos hx hxy he

theorem rectangle : (B+1)*near n c q ≤ n+1 := by
  let f : Fin (B+1) × Fin (near n c q) → Fin (n+1) :=
    fun u => Fold.residue (n+1) ((c:ℤ)*u.1.val+u.2.val)
  have hinj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have h₁ : (c:ℤ)*x.val+i.val ≡ (c:ℤ)*y.val+j.val [ZMOD (↑(n+1 : ℕ) : ℤ)] := by
      have hi := (Fold.residue_congr (n+1) ((c:ℤ)*x.val+i.val)).symm
      change Fold.residue (n+1) _ = Fold.residue (n+1) _ at he
      rw [he] at hi
      exact hi.trans (Fold.residue_congr (n+1) _)
    have h₂ : (c:ℤ)*x.val-c*y.val ≡ (j.val:ℤ)-i.val [ZMOD (↑(n+1 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd] at h₁ ⊢
      convert h₁ using 1
      ring
    have hxy : x = y := by
      apply Fin.ext
      by_contra hne
      have ht := h.separate (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt) hne h₂
      rw [abs_eq_max_neg] at ht
      omega
    subst y
    have hj : i = j := by
      apply Fin.ext
      have ht := value_le n c q
      have hle : near n c q ≤ n := (min_le_left _ _).trans ht
      have hij := h₁.sub (Int.ModEq.refl ((c:ℤ)*x.val))
      simp only [add_sub_cancel_left, Int.natCast_modEq_iff] at hij
      exact hij.eq_of_lt_of_lt (by omega) (by omega)
    subst j
    rfl
  simpa using Fintype.card_le_of_injective f hinj

theorem small : B * near n c q ≤ n := by
  have hh := h.rectangle
  rw [Nat.add_mul, one_mul] at hh
  have := h.nonzero
  omega

end Closest
end Balance.Interval
