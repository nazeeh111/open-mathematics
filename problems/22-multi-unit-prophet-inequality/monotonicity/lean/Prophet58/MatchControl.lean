import Prophet58.MatchCount
import Prophet58.MatchLaw

/-! In loss coordinates the premium and zero offers have fixed
optimal actions. The decision on the intermediate offer depends on
the two continuation losses. -/
namespace Prophet58.Match.Offer
noncomputable section
open Real
variable (F : Offer)

theorem one_step (j b : ℕ) :
    F.loss (j+1) (b+1) =
      (1-F.s)*F.loss j (b+1)+F.q*F.loss (j+1) b+
      (F.s-F.q)*min (F.h+F.loss j (b+1)) (F.loss (j+1) b) := by
  unfold loss
  rw [Nat.add_succ (j+1),F.bellman]
  dsimp only
  let A := F.value (j+1+b) j
  let B := F.value (j+1+b) (j+1)
  have ha : A ≤ B := online_mono F.law _ _
  have hb : B ≤ 1+F.h+A := F.slot _ _
  rw [max_eq_right ha,max_eq_left hb,show j+(b+1)=j+1+b by omega,Nat.cast_succ]
  have e : min (F.h+(j*(1+F.h)-A)) (((j:ℝ)+1)*(1+F.h)-B) =
      ((j:ℝ)+1)*(1+F.h)-max (1+A) B := by
    rcases le_total (1+A) B with w|w
    · rw [max_eq_right w,min_eq_right (by linarith only [w])]
    rw [max_eq_left w,min_eq_left (by linarith only [w])]
    ring
  rw [e]
  unfold A B
  ring

theorem reject (j b : ℕ) :
    F.loss (j+1) (b+1) ≤
      (1-F.s)*F.loss j (b+1)+F.s*F.loss (j+1) b := by
  rw [F.one_step]
  have v := mul_le_mul_of_nonneg_left
    (min_le_right (F.h+F.loss j (b+1)) (F.loss (j+1) b)) F.mid_pos.le
  linarith only [v]

theorem accept (j b : ℕ) :
    F.loss (j+1) (b+1) ≤
      (1-F.q)*F.loss j (b+1)+F.q*F.loss (j+1) b+(F.s-F.q)*F.h := by
  rw [F.one_step]
  have v := mul_le_mul_of_nonneg_left
    (min_le_left (F.h+F.loss j (b+1)) (F.loss (j+1) b)) F.mid_pos.le
  linarith only [v]

theorem nonneg (j b : ℕ) : 0 ≤ F.loss j b := sub_nonneg.mpr (F.bound j _)

theorem first (j b : ℕ) : F.loss j b ≤ j*(F.q+F.h*F.s) := by
  have t := F.income j b
  rw [F.moment] at t
  unfold loss
  linarith only [t]

theorem prefer {j : ℕ} (h : (j+1:ℝ)*(F.q+F.h*F.s) ≤ F.h) (b : ℕ) :
    F.loss (j+1) (b+1) = (1-F.s)*F.loss j (b+1)+F.s*F.loss (j+1) b := by
  have g := F.first (j+1) b
  rw [Nat.cast_succ] at g
  rw [F.one_step,min_eq_right ((g.trans h).trans (le_add_of_nonneg_right
    (F.nonneg j (b+1))))]
  ring

theorem high_only {k : ℕ} (h : (k:ℝ)*(F.q+F.h*F.s) ≤ F.h)
    (e : F.q=F.s^2) (j b : ℕ) (hj : j ≤ k) :
    F.loss j b = (F.h+F.s)*miss j b F.s := by
  induction j generalizing b with
  | zero => rw [F.loss_zero,nil,mul_zero]
  | succ j hj' =>
    induction b with
    | zero => rw [F.loss_full,full,e];ring
    | succ b hb =>
      have y : 0 ≤ F.q+F.h*F.s := add_nonneg F.zero_pos.le (mul_nonneg F.premium.le F.pos.le)
      have n := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hj : ((j+1:ℕ):ℝ) ≤ k) y).trans h
      rw [Nat.cast_succ] at n
      rw [F.prefer n b,more,hj' _ (by omega),hb]
      ring

theorem positives (j b : ℕ) : F.loss j b ≤ miss j b F.q+F.h*j*F.s := by
  induction j generalizing b with
  | zero => simp [F.loss_zero,nil]
  | succ j hj =>
    induction b with
    | zero => rw [F.loss_full,full];exact le_of_eq (by ring)
    | succ b hb =>
      refine (F.accept _ _).trans ?_
      have r := mul_le_mul_of_nonneg_left (hj (b+1))
        (sub_nonneg.mpr (F.inside.le.trans F.below.le))
      have t := mul_le_mul_of_nonneg_left hb F.zero_pos.le
      rw [more]
      simp only [Nat.cast_succ] at t ⊢
      linarith only [r,t,mul_nonneg (mul_nonneg F.zero_pos.le F.high_pos.le) F.premium.le]

theorem positives_bound (j b : ℕ) :
    F.loss j b ≤ coef j b*F.q^(b+1)+F.h*j*F.s :=
  (F.positives _ _).trans (add_le_add (upper F.zero_pos.le
    (F.inside.le.trans F.below.le) _ _) le_rfl)

end
end Prophet58.Match.Offer
