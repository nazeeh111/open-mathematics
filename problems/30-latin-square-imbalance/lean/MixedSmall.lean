import MixedFamily

/-! Smaller prime cases of the mixed-column obstruction. The checks here
are one-dimensional estimates for at most fifteen omitted ranks. -/

namespace Balance.Mixed
open Finset Fold Interval Prime Cyclic

def number (n b : ℕ) (a : ℤ) : ℤ :=
  (total (fun i =>
    let x : Fin (n+1) := residue (n+1) i
    (|compressed b x - compressed b (stretch a x)|).toNat) (n+1) : ℤ)

theorem number_eq (n b : ℕ) (a : ℤ) :
    number n b a = reducedSum (n+1) b a := by
  unfold number reducedSum
  rw [total_eq]
  refine sum_congr rfl fun i _ => ?_
  have he : residue (n+1) (i.val : ℤ) = i := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [residue_val, Int.emod_eq_of_lt (by omega) (by omega)]
  dsimp only
  rw [he, Int.toNat_of_nonneg (abs_nonneg _)]

def test23 (b : ℕ) : Bool :=
  decide (3 * number 22 b (-1) + 20 * number 22 b (-2) +
    30 * number 22 b (-3) + 2 * number 22 b (-4) < 55 * (2 * low 22))

def test29 (b : ℕ) : Bool :=
  decide (2 * number 28 b 2 + 11 * number 28 b 3 - 9 * number 28 b (-2) >
      13 * (2 * (low 28 + 2)) - 9 * (2 * low 28))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma pass23 : allBelow test23 12 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma pass29 : allBelow test29 15 = true := by decide +kernel

lemma no23 {hp : (22+1).Prime} {P : Layout 22} (h : Family hp P) : ¬ P.window := by
  intro win
  obtain ⟨b,hb,H⟩ := family_bounds h win
  have each (s : Fin 22) := (all_iff test23 12).mp pass23 (b s) (by have := hb s; omega)
  simp only [test23, decide_eq_true_eq, number_eq] at each
  have hs := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 22))) univ_nonempty (fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  simp only [sum_add_distrib, ← mul_sum] at hs
  have h1 := (H 21 (by decide) (-1) (by decide)).1
  have h2 := (H 20 (by decide) (-2) (by decide)).1
  have h3 := (H 19 (by decide) (-3) (by decide)).1
  have h4 := (H 18 (by decide) (-4) (by decide)).1
  linarith only [hs,h1,h2,h3,h4]

lemma no29 {hp : (28+1).Prime} {P : Layout 28} (h : Family hp P) : ¬ P.window := by
  intro win
  obtain ⟨b,hb,H⟩ := family_bounds h win
  have each (s : Fin 28) := (all_iff test29 15).mp pass29 (b s) (by have := hb s; omega)
  simp only [test29, decide_eq_true_eq, number_eq] at each
  have hs := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 28))) univ_nonempty (fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at hs
  have h1 := (H 1 (by decide) 2 (by decide)).2
  have h2 := (H 2 (by decide) 3 (by decide)).2
  have h3 := (H 26 (by decide) (-2) (by decide)).1
  linarith only [hs,h1,h2,h3]

def good (n b c : ℕ) : Bool :=
  Nat.beq c 0 ||
    decide (number n b (↑(c+1:ℕ) : ℤ) = 2 * low n ∨
      number n b (↑(c+1:ℕ) : ℤ) = 2 * (low n + 2))

lemma works {n b : ℕ} (hp : (n+1).Prime) (hb : 2*b ≤ n)
    (test : allBelow (good n b) n = true) : (design hp hb).window := by
  intro i j hij
  obtain ⟨c,hc⟩ := (mul_bij hp i).surjective j
  rw [mul_commuted hp] at hc
  subst j
  have H := (all_iff _ n).mp test c.val c.isLt
  have hn : c.val ≠ 0 := fun eq => hij ((mul_ident hp c i).mpr eq).symm
  simp only [good, Bool.or_eq_true, Nat.beq_eq, hn, false_or, decide_eq_true_eq, number_eq,
    paired_sum _ (specified hp hb i c (↑(c.val+1:ℕ) : ℤ) (Int.ModEq.refl _))] at H
  omega

theorem four (hp : (4+1).Prime) : (design hp (b := 1) (by decide)).window :=
  works hp _ (by decide +kernel)
theorem ten (hp : (10+1).Prime) : (design hp (b := 2) (by decide)).window :=
  works hp _ (by decide +kernel)

end Balance.Mixed
