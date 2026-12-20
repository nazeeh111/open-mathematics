import Stable

/-!
# Congruences on the orbit of two stable cuts

The permutation advances a row by matching the symbol at rank zero
to the symbol at rank d.
-/

namespace Balance.Rotation
open Function
variable {n : ℕ} [NeZero n]

noncomputable def matching (P : Layout n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (atZero P)
    (Finite.injective_iff_bijective.mp fun _ _ e => by
      by_contra h
      exact zero_diff P h e)

noncomputable def advance (P : Layout n) {d : ℕ} (hd : d ≤ n) : Equiv.Perm (Fin n) :=
  (matching P).trans (matching (rotate P d hd)).symm

lemma at_advance (P : Layout n) {d : ℕ} (hd : d ≤ n) (i : Fin n) :
    atZero (rotate P d hd) (advance P hd i) = atZero P i :=
  (matching (rotate P d hd)).apply_symm_apply _

lemma first_step (P : Layout n) {d : ℕ} (hd : d < n) (i : Fin n) :
    rank P (advance P hd.le i) (atZero P i) = d := by
  have e := (zero_iff (rotate P d hd.le) (advance P hd.le i) (atZero P i)).mpr
    (at_advance P hd.le i).symm
  rw [rank_rotate] at e
  have hp : 0 ≤ rank P (advance P hd.le i) (atZero P i) := by unfold rank; omega
  split at e <;> omega

def entry (P : Layout n) (i j : Fin n) := rank P i (atZero P j)

lemma cross (P : Layout n) {d : ℕ} (hd : d ≤ n)
    (hy : Stable (rotate P d hd)) (i j : Fin n) :
    ∃ b : ℤ, |entry P (advance P hd i) j + entry P (advance P hd j) i -
      2*d - b*n| ≤ 1 := by
  obtain ⟨b,hb⟩ := skew _ hy (advance P hd i) (advance P hd j)
  rw [at_advance, at_advance, rank_rotate, rank_rotate, abs_eq_max_neg] at hb
  have h : (if advance P hd i = advance P hd j then (0:ℤ) else 1) ≤ 1 := by
    split <;> omega
  replace hb := hb.trans h
  unfold entry
  split_ifs at hb
  · refine ⟨b-2, ?_⟩
    rw [abs_eq_max_neg, sub_mul]; omega
  · refine ⟨b-1, ?_⟩
    rw [abs_eq_max_neg, sub_mul]; omega
  · refine ⟨b-1, ?_⟩
    rw [abs_eq_max_neg, sub_mul]; omega
  · exact ⟨b, by rw [abs_eq_max_neg]; omega⟩

theorem positive_gap (P : Layout n) {d : ℕ} (hd : d < n)
    (hx : Stable P) (hy : Stable (rotate P d hd.le)) (k : ℕ) (i : Fin n) :
    ∃ b : ℤ, |entry P ((advance P hd.le)^[k+1] i) i -
      ((k:ℤ)+1)*d - b*n| ≤ k := by
  let T := advance P hd.le
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    cases k with
    | zero =>
      refine ⟨0, ?_⟩
      rw [iterate_one, entry, first_step P hd]
      simp
    | succ k =>
      obtain ⟨b,hb⟩ := cross P hd.le hy (T^[k+1] i) i
      change |entry P (T (T^[k+1] i)) i + entry P (T i) (T^[k+1] i) -
        2*d - b*n| ≤ 1 at hb
      rw [← iterate_succ_apply' T (k+1), iterate_succ_apply T k, abs_eq_max_neg] at hb
      change ∃ c : ℤ, |entry P (T^[k+1+1] i) i -
        ((↑(k+1):ℤ)+1)*d - c*n| ≤ (↑(k+1):ℤ)
      change max (entry P (T^[k+1+1] i) i + entry P (T i) (T^[k] (T i)) -
        2*d - b*n) (-(entry P (T^[k+1+1] i) i + entry P (T i) (T^[k] (T i)) -
        2*d - b*n)) ≤ 1 at hb
      cases k with
      | zero =>
        refine ⟨b, ?_⟩
        have dz : entry P (T i) (T i) = 0 :=
          (zero_iff P _ _).mpr rfl
        simp only [iterate_zero_apply, dz] at hb
        rw [abs_eq_max_neg]
        simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_add] at hb ⊢
        apply max_le <;> linarith only [le_of_max_le_left hb, le_of_max_le_right hb]
      | succ k =>
        obtain ⟨c,hc⟩ := ih k (by omega) (T i)
        obtain ⟨a,ha⟩ := skew _ hx (T i) (T^[k+1] (T i))
        have hle : (if T i = T^[k+1] (T i) then (0:ℤ) else 1) ≤ 1 := by
          split <;> omega
        replace ha := ha.trans hle
        change |entry P (T^[k+1] (T i)) (T i) - ((k:ℤ)+1)*d - c*n| ≤ k at hc
        change |entry P (T i) (T^[k+1] (T i)) + entry P (T^[k+1] (T i)) (T i) -
          a*n| ≤ 1 at ha
        refine ⟨b-a+c, ?_⟩
        rw [abs_eq_max_neg] at ha hc ⊢
        simp only [Nat.cast_add, Nat.cast_one] at hb ha hc ⊢
        apply max_le <;> linarith only [le_of_max_le_left hb, le_of_max_le_right hb,
          le_of_max_le_left ha, le_of_max_le_right ha, le_of_max_le_left hc,
          le_of_max_le_right hc]

theorem cycle_length (P : Layout n) {d : ℕ} (hd : d < n) (hd' : 0 < d)
    (hx : Stable P) (hy : Stable (rotate P d hd.le)) (k : ℕ) (i : Fin n)
    (he : (advance P hd.le)^[k+1] i = i) : n+1 ≤ (k+1)*(d+1) := by
  obtain ⟨b,hb⟩ := positive_gap P hd hx hy k i
  have hz : entry P i i = 0 := (zero_iff P _ _).mpr rfl
  rw [he, hz, abs_eq_max_neg] at hb
  have hk : (k:ℤ)+1 ≤ ((k:ℤ)+1)*d := by
    simpa using mul_le_mul_of_nonneg_left (by omega : (1:ℤ) ≤ d)
      (by omega : (0:ℤ) ≤ (k:ℤ)+1)
  have hbn : b < 0 := by
    by_contra h
    have := mul_nonneg (le_of_not_gt h) (by omega : (0:ℤ) ≤ n)
    omega
  have hbn' := mul_le_mul_of_nonneg_right (show b ≤ -1 by omega) (by omega : (0:ℤ) ≤ n)
  have h : (n:ℤ)+1 ≤ ((k:ℤ)+1)*(d+1) := by rw [mul_add,mul_one]; omega
  exact_mod_cast h

end Balance.Rotation
