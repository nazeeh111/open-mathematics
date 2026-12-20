import Equality

/-!
# Changing the first column of a Latin square

Ranks are indexed from zero. Subtraction of the starting rank wraps at
zero, but all subsequent distances are taken on the ordinary line.
-/

namespace Balance.Rotation
open Finset
variable {n : ℕ}

def turn (h : ℕ) (hh : h ≤ n) (x : Fin n) : Fin n :=
  ⟨if x.val < h then x.val + n - h else x.val - h, by split <;> omega⟩

lemma turn_bijective (h : ℕ) (hh : h ≤ n) : Function.Bijective (turn h hh) := by
  refine Finite.injective_iff_bijective.mp fun x y e => ?_
  have := congrArg Fin.val e
  dsimp only [turn] at this
  split_ifs at this <;> exact Fin.ext (by omega)

noncomputable def rotate (P : Layout n) (h : ℕ) (hh : h ≤ n) : Layout n where
  pos i := (P.pos i).trans (Equiv.ofBijective _ (turn_bijective h hh))
  col s := (turn_bijective h hh).comp (P.col s)

def rank (P : Layout n) (i s : Fin n) : ℤ := (P.pos i s).val

theorem rank_rotate (P : Layout n) {h : ℕ} (hh : h ≤ n) (i s : Fin n) :
    rank (rotate P h hh) i s =
      if rank P i s < h then rank P i s + n - h else rank P i s - h := by
  change ((turn h hh (P.pos i s)).val : ℤ) = _
  dsimp only [rank, turn]
  split_ifs <;> omega

def liftRank (n : ℕ) (x : ℤ) := 2*x-(n:ℤ)+1

def gram (P : Layout n) (i j : Fin n) :=
  ∑ s, liftRank n (rank P i s) * liftRank n (rank P j s)

def squared (P : Layout n) (i j : Fin n) :=
  ∑ s, (rank P i s - rank P j s)^2

lemma row_sq (P : Layout n) (i : Fin n) :
    ∑ s, liftRank n (rank P i s)^2 =
      ∑ s : Fin n, liftRank n s.val ^ 2 :=
  Equiv.sum_comp (P.pos i) (fun x => liftRank n x.val ^ 2)

theorem gram_squared (P : Layout n) (i j : Fin n) :
    gram P i j + 2*squared P i j = ∑ s : Fin n, liftRank n s.val ^ 2 := by
  have point (s : Fin n) :
      2*(liftRank n (rank P i s)*liftRank n (rank P j s)
        +2*(rank P i s-rank P j s)^2) =
      liftRank n (rank P i s)^2+liftRank n (rank P j s)^2 := by
    unfold liftRank
    ring
  have total := sum_congr (s₁ := univ) rfl (fun s _ => point s)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib, row_sq, row_sq] at total
  unfold gram squared
  linarith

lemma point_change (x y N k : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x < N)
    (hy' : y < N) :
    let a := if x < k then x + N - k else x - k
    let b := if y < k then y + N - k else y - k
    (a-b)^2 - (x-y)^2 = N*(|a-b|-|x-y|) := by
  dsimp
  split_ifs
  · rw [show x+N-k-(y+N-k)=x-y by ring]
    ring
  · rw [abs_of_nonneg (show 0 ≤ x+N-k-(y-k) by omega),
      abs_of_nonpos (show x-y ≤ 0 by omega)]
    ring
  · rw [abs_of_nonpos (show x-k-(y+N-k) ≤ 0 by omega),
      abs_of_nonneg (show 0 ≤ x-y by omega)]
    ring
  · rw [show x-k-(y-k)=x-y by ring]
    ring

theorem squared_change (P : Layout n) (h : ℕ) (hh : h ≤ n) (i j : Fin n) :
    squared (rotate P h hh) i j - squared P i j =
      (n:ℤ)*((rotate P h hh).D i j - P.D i j) := by
  let Q := rotate P h hh
  change (∑ s, (rank Q i s-rank Q j s)^2) - (∑ s, (rank P i s-rank P j s)^2) =
    (n:ℤ)*((∑ s, |rank Q i s-rank Q j s|) - ∑ s, |rank P i s-rank P j s|)
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro s _
  dsimp only [Q]
  rw [rank_rotate, rank_rotate]
  exact point_change _ _ _ _ (by unfold rank; omega) (by unfold rank; omega)
    (by unfold rank; omega) (by unfold rank; omega)

/-- The Gram matrix uses integral entries 2p-n+1. -/
theorem gram_change (P : Layout n) (h : ℕ) (hh : h ≤ n) (i j : Fin n) :
    gram (rotate P h hh) i j - gram P i j =
      -2*(n:ℤ)*((rotate P h hh).D i j - P.D i j) := by
  linarith only [gram_squared P i j, gram_squared (rotate P h hh) i j,
    squared_change P h hh i j]

lemma close (P Q : Layout n) (hp : P.window) (hq : Q.window) (i j : Fin n) :
    |Q.D i j - P.D i j| ≤ 2 := by
  by_cases h : i = j
  · subst j; simp
  have p := hp i j h
  have q := hq i j h
  rw [abs_eq_max_neg]
  omega

theorem gram_window (P : Layout n) (h : ℕ) (hh : h ≤ n)
    (hp : P.window) (hq : (rotate P h hh).window) (i j : Fin n) :
    |gram (rotate P h hh) i j - gram P i j| ≤ 4*(n:ℤ) := by
  rw [gram_change, abs_eq_max_neg]
  have e := close P _ hp hq i j
  rw [abs_eq_max_neg] at e
  have h₁ := mul_le_mul_of_nonneg_left (le_of_max_le_left e) (by omega : (0:ℤ) ≤ n)
  have h₂ := mul_le_mul_of_nonneg_left (le_of_max_le_right e) (by omega : (0:ℤ) ≤ n)
  apply max_le <;> linarith only [h₁,h₂]

end Balance.Rotation
