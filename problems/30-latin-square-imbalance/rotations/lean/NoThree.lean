import Paths
import RunSum

/-! Summing over the symbols of a genuine Latin square. -/

namespace Balance.Rotation
open Finset
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma cycle_total (P : Layout n) (T : Equiv.Perm (Fin n)) :
    ∑ i, P.D i (T i) = ∑ s, variation (fun i => P.pos i s) T := by
  unfold Layout.D variation
  rw [sum_comm]

theorem forced_total (P : Layout n) (hn : 7 ≤ n)
    (h : Stable P) (g : Stable (rotate P 1 (by omega))) :
    4*(∑ i, P.D i (advance P (d:=1) (by omega) i)) ≤ (n:ℤ)*limit n := by
  have up := sum_le_sum (s := univ) fun s _ =>
    column_limit (fun i => P.pos i s) (P.col s) _ (paths P (by omega) h g s) hn
  rw [← mul_sum,← cycle_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at up
  exact up

theorem neighbors (P : Layout n) (hn : 1 < n) (hp : P.window) (i : Fin n) :
    low n ≤ P.D i (advance P hn.le i) := by
  have e : i ≠ advance P hn.le i := by
    intro h
    have k := first_step P hn i
    rw [← h,(zero_iff P i (atZero P i)).mpr rfl] at k
    omega
  rcases hp _ _ e with p|p <;> omega

theorem incompatible (P : Layout n) (hn : n % 3 = 1) (hl : 11 ≤ n)
    (hp : P.window) (h : Stable P) (g : Stable (rotate P 1 (by omega))) : False := by
  have up := forced_total P (by omega) h g
  have lb := sum_le_sum (s := univ) fun i _ => neighbors P (by omega) hp i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lb
  have hlt := mul_lt_mul_of_pos_left (limit_strict hn hl) (by omega : (0:ℤ) < n)
  linarith only [up,lb,hlt]

/-- Three consecutive choices of the first column, using ordinary distances. -/
theorem no_three_large (P : Layout n) (hn : n % 3 = 1) (hl : 11 ≤ n) :
    let Q := rotate P 1 (by omega)
    let R := rotate Q 1 (by omega)
    let b : ℚ := 4*(n:ℚ)*(n-1)/9
    ¬ (P.imbalance = b ∧ Q.imbalance = b ∧ R.imbalance = b) := by
  intro Q R b
  rintro ⟨hp,hq,hr⟩
  have a := (P.equality hn).mp hp
  have c := (Q.equality hn).mp hq
  have d := (R.equality hn).mp hr
  exact incompatible P hn hl a (stable_pair P a _ c) (stable_pair Q c _ d)

end Balance.Rotation
