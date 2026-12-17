import Origin

/-!
# A single stable cut and the progression on a cycle

All congruence errors below are inequalities over the integers with
explicit multiples of n.
-/

namespace Balance.Rotation
open Finset
variable {n : ℕ} [NeZero n]

def atZero (P : Layout n) (i : Fin n) := (P.pos i).symm 0

def Stable (P : Layout n) : Prop :=
  ∀ i j, |(rotate P 1 (Nat.pos_of_ne_zero (NeZero.ne n))).D i j - P.D i j| ≤ 2

lemma zero_iff (P : Layout n) (i s : Fin n) : rank P i s = 0 ↔ s = atZero P i := by
  unfold rank atZero
  have eq : ((P.pos i s).val : ℤ) = 0 ↔ P.pos i s = 0 := by
    rw [Fin.ext_iff, Fin.val_zero]
    omega
  rw [eq]
  constructor
  · intro h; exact (P.pos i).injective (h.trans ((P.pos i).apply_symm_apply 0).symm)
  · intro h; rw [h]; exact (P.pos i).apply_symm_apply _

lemma zero_diff (P : Layout n) {i j : Fin n} (h : i ≠ j) :
    atZero P i ≠ atZero P j := by
  intro e
  have v : P.pos i (atZero P i) = P.pos j (atZero P i) := by
    calc
      P.pos i (atZero P i) = 0 := (P.pos i).apply_symm_apply _
      _ = P.pos j (atZero P i) := by rw [e]; exact ((P.pos j).apply_symm_apply 0).symm
  exact h ((P.col _).injective v)

theorem one_change (P : Layout n) (hh : 1 ≤ n) (i j : Fin n) (h : i ≠ j) :
    (rotate P 1 hh).D i j - P.D i j =
      2*((n:ℤ)-rank P i (atZero P j)-rank P j (atZero P i)) := by
  let Q := rotate P 1 hh
  have step (s : Fin n) :
      |rank Q i s - rank Q j s| - |rank P i s-rank P j s| =
      (if s = atZero P i then (n:ℤ)-2*rank P j s else 0) +
      (if s = atZero P j then (n:ℤ)-2*rank P i s else 0) := by
    have hx : 0 ≤ rank P i s ∧ rank P i s < n := by unfold rank; omega
    have hy : 0 ≤ rank P j s ∧ rank P j s < n := by unfold rank; omega
    have e := zero_diff P h
    have z : rank P i s = 0 → rank P j s ≠ 0 := fun hi hj =>
      e (((zero_iff _ _ _).mp hi).symm.trans ((zero_iff _ _ _).mp hj))
    dsimp only [Q]
    simp only [rank_rotate, ← zero_iff]
    simp only [abs_eq_max_neg]
    split_ifs <;> omega
  change (∑ s, |rank Q i s - rank Q j s|) - (∑ s, |rank P i s-rank P j s|) = _
  rw [← sum_sub_distrib]
  simp_rw [step]
  rw [sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
  ring

theorem stable_pair (P : Layout n) (hp : P.window) (hh : 1 ≤ n)
    (hq : (rotate P 1 hh).window) : Stable P :=
  close _ _ hp hq

/-- At a stable cut the two cross ranks add to n within one unit. -/
theorem skew (P : Layout n) (hs : Stable P) (i j : Fin n) :
    ∃ b : ℤ, |rank P i (atZero P j)+rank P j (atZero P i)-b*n| ≤
      if i = j then 0 else 1 := by
  by_cases h : i = j
  · subst j
    refine ⟨0, ?_⟩
    have e := (zero_iff P i (atZero P i)).mpr rfl
    simp [e]
  · refine ⟨1, ?_⟩
    have e := hs i j
    rw [one_change P _ i j h, abs_eq_max_neg] at e
    rw [if_neg h, abs_eq_max_neg]
    omega

end Balance.Rotation
