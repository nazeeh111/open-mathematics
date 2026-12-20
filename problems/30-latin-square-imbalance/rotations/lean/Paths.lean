import Progression
import Runs

/-! Forced paths on either side of every cut. -/

namespace Balance.Rotation
open Finset Function
variable {n : ℕ}

lemma no_return (T : Equiv.Perm (Fin n))
    (h : ∀ k i, 2*(k+1) ≤ n → T^[k+1] i ≠ i)
    (i : Fin n) (x y : ℕ) (he : T^[x] i = T^[y] i)
    (hx : 2*x ≤ n) (hy : 2*y ≤ n) : x = y := by
  have one (r s : ℕ) (hs : 2*s ≤ n) (he : T^[r] i = T^[s] i) : s ≤ r := by
    by_contra hr
    obtain ⟨a,ha⟩ : ∃ a : ℕ, s = (a+1) + r := ⟨s-r-1,by omega⟩
    rw [ha,iterate_add_apply] at he
    exact h a _ (by omega) he.symm
  exact Nat.le_antisymm (one y x hx he.symm) (one x y hy he)

lemma inv_iterate (T : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) :
    T^[k] (T.symm^[k] i) = i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply,iterate_succ_apply' T.symm,Equiv.apply_symm_apply,ih]

variable [NeZero n]

lemma index_entry (P : Layout n) (i j : Fin n) :
    0 ≤ entry P i j ∧ entry P i j < n := by
  unfold entry rank; omega

theorem forward (P : Layout n) (hn : 1 < n)
    (h : Stable P) (g : Stable (rotate P 1 hn.le))
    (k : ℕ) (i : Fin n) (hk : 2*(k+1) ≤ n) :
    1 ≤ entry P ((advance P hn.le)^[k+1] i) i ∧
    entry P ((advance P hn.le)^[k+1] i) i ≤ 2*(k:ℤ)+1 := by
  obtain ⟨b,hb⟩ := positive_gap P hn h g k i
  have hr := index_entry P ((advance P hn.le)^[k+1] i) i
  rw [abs_eq_max_neg,Nat.cast_one,mul_one] at hb
  rcases lt_trichotomy b 0 with he|he|he
  · have := mul_le_mul_of_nonneg_right (by omega : b ≤ -1) (by omega : (0:ℤ) ≤ n)
    omega
  · subst b; rw [zero_mul] at hb; omega
  · have := mul_le_mul_of_nonneg_right (by omega : 1 ≤ b) (by omega : (0:ℤ) ≤ n)
    omega

theorem backward (P : Layout n) (hn : 1 < n)
    (h : Stable P) (g : Stable (rotate P 1 hn.le))
    (k : ℕ) (i : Fin n) (hk : 2*(k+1) ≤ n) :
    (n:ℤ)-2*(k+1) ≤ entry P ((advance P hn.le).symm^[k+1] i) i := by
  let T := advance P hn.le
  let j := T.symm^[k+1] i
  have hj : T^[k+1] j = i := inv_iterate T (k+1) i
  have he : i ≠ j := by
    intro hij
    have hl := cycle_length P hn (by omega) h g k j (hj.trans hij)
    omega
  have hf := forward P hn h g k j hk
  change 1 ≤ entry P (T^[k+1] j) j ∧ entry P (T^[k+1] j) j ≤ 2*(k:ℤ)+1 at hf
  rw [hj] at hf
  have hz : entry P j i ≠ 0 := by
    intro h0
    exact zero_diff P he ((zero_iff P j (atZero P i)).mp h0)
  have hr := index_entry P j i
  have hs := h i j
  rw [one_change P _ _ _ he,abs_eq_max_neg] at hs
  change max (2*((n:ℤ)-entry P i j-entry P j i))
    (-(2*((n:ℤ)-entry P i j-entry P j i))) ≤ 2 at hs
  change (n:ℤ)-2*(↑k+1) ≤ entry P j i
  omega

theorem paths (P : Layout n) (hn : 1 < n)
    (h : Stable P) (g : Stable (rotate P 1 hn.le)) (s : Fin n) :
    PathBounds (fun i => P.pos i s) (advance P hn.le) := by
  let T := advance P hn.le
  have hT (k : ℕ) (i : Fin n) (hk : 2*(k+1) ≤ n) : T^[k+1] i ≠ i := by
    intro he
    have hl := cycle_length P hn (by omega) h g k i he
    omega
  have hU (k : ℕ) (i : Fin n) (hk : 2*(k+1) ≤ n) : T.symm^[k+1] i ≠ i := by
    intro he
    have e := inv_iterate T (k+1) i
    rw [he] at e
    exact hT k i hk e
  obtain ⟨i,hi⟩ := (matching P).surjective s
  change atZero P i = s at hi
  subst s
  constructor
  · intro l hl
    refine ⟨fun k => T^[k] i, ?_, ?_⟩
    · intro a ha b hb e
      simp only [mem_coe, mem_range] at ha hb
      exact no_return T hT i a b e (by omega) (by omega)
    · intro j hj
      have a := (forward P hn h g j i (by omega)).2
      change entry P (T^[j+1] i) i ≤ 2*(j:ℤ)+1 at a
      rw [iterate_succ_apply'] at a
      change (P.pos (T^[j] i) (atZero P i)).val < l ∧
        (P.pos (T (T^[j] i)) (atZero P i)).val < l
      unfold entry rank at a
      refine ⟨?_, by omega⟩
      cases j with
      | zero =>
        rw [iterate_zero_apply,atZero,Equiv.apply_symm_apply,Fin.val_zero]; omega
      | succ j =>
        have b := (forward P hn h g j i (by omega)).2
        change entry P (T^[j+1] i) i ≤ 2*(j:ℤ)+1 at b
        unfold entry rank at b
        omega
  · intro l hl
    refine ⟨fun k => T.symm^[k+2] i, ?_, ?_⟩
    · intro a ha b hb e
      simp only [mem_coe, mem_range] at ha hb
      have := no_return T.symm hU i (a+2) (b+2) e (by omega) (by omega)
      omega
    · intro j hj
      have a := backward P hn h g (j+1) i (by omega)
      have b := backward P hn h g j i (by omega)
      change (n:ℤ)-2*(↑(j+1)+1) ≤ entry P (T.symm^[j+2] i) i at a
      change (n:ℤ)-2*(↑j+1) ≤ entry P (T.symm^[j+1] i) i at b
      change l ≤ (P.pos (T.symm^[j+2] i) (atZero P i)).val ∧
        l ≤ (P.pos (T (T.symm^[j+2] i)) (atZero P i)).val
      have e : T (T.symm^[j+2] i) = T.symm^[j+1] i := by
        rw [iterate_succ_apply' T.symm (j+1),Equiv.apply_symm_apply]
      rw [e]
      unfold entry rank at a b
      omega

end Balance.Rotation
