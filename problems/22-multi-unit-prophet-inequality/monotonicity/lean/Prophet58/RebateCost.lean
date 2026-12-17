import Prophet58.RebateMove
import Prophet58.PairQuadratic

/-! The comparison applies until the first cleared split. Below such
a split the depletion cost vanishes, with no need to maintain a lower
bound on the spatial coordinate. -/
namespace Prophet58.Rebate
noncomputable section

def net (N y : ℝ) (t : Tree) := cost y t - 5*forced t/16 - sumFee (payment N) t

theorem net_step (N y p w z : ℝ) (s r : Tree) :
    net N y (.step p w z s r) = mix p (net N w s) (net N z r)-payment N p := by
  simp only [net,cost,forced,sumFee,mix]
  ring

variable {b m j : ℕ} {t : Tree} {N y w p cap : ℝ}

theorem cleared (hn : 0 < N) (h : Valid (m+2) cap (feedback m) b y t)
    (hz : y = 0) : net N y t ≤ 0 := by
  rw [net,zero_cost h hz]
  linarith only [Pair.forced_nn h,sum_nonneg h (fun p _ _ => payment_nn hn p)]

theorem tick_nn (m b : ℕ) : 0 ≤ tick m b := by unfold tick;positivity

theorem tick_lt (h : b ≤ m+2) : tick m b < 120 := by
  rw [tick,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have e : (b:ℝ) ≤ m+2 := by exact_mod_cast h
  linarith only [e]

theorem tick_inc (m b : ℕ) : tick m (b+1) = tick m b + 120/(m+6:ℝ) := by
  rw [tick,tick,Nat.cast_succ,add_mul,one_mul]

theorem move_take (m b j : ℕ) (w : ℝ) :
    position j (b+1) w =
      position (j+1) b (feedback m w) + (16-16*(1+feedback m w-w)) := by
  simp only [position,Nat.cast_succ]
  ring

theorem move_root (m b j : ℕ) (w p : ℝ) :
    position (j+1) (b+1) (req p w (feedback m w)) =
      position (j+1) b (feedback m w) - p*(16*(1+feedback m w-w)) := by
  simp only [position,Nat.cast_succ,req_right]
  ring

variable (P : Model)

theorem Model.walk (hn : 120 ≤ (m:ℝ)+6) (h : Valid (m+2) cap (feedback m) b y t)
    (fit : Fits j b t) (hj : j ≤ 4) (hb : b ≤ m+2) (hx : 0 ≤ position j b y) :
    net (m+6) y t ≤ P.value j (tick m b) (position j b y) := by
  induction h generalizing j with
  | full =>
    simp only [net,cost,forced,sumFee,mul_zero,zero_div,sub_zero]
    exact P.nonneg _ (tick_nn _ _) hx
  | @forced y j c =>
    cases fit with
    | forced l =>
      have a := P.boundary (show 1 ≤ l+1 by omega) hj hx
      simp only [net,cost,forced,sumFee,position,tick,Nat.cast_zero,Nat.cast_succ,
        zero_mul,sub_zero] at a ⊢
      linarith only [a,Nat.cast_nonneg (α := ℝ) l]
  | @step b y p w s r _ _ hp _ hu _ rule vl vr il ir =>
    cases fit with
    | @step k _ _ _ _ _ _ fs fr =>
      rw [net_step,sub_le_iff_le_add]
      rcases rule with e|⟨_,hw,hz⟩
      · have gh := mul_nonneg (show (0:ℝ) ≤ 16 by norm_num) (Pair.jump vl.range.1 vl.range.2)
        have gl := jump_le vl.range.1 vl.range.2
        subst y
        rw [move_root] at hx ⊢
        have h₀ : 0 ≤ position (k+1) b (feedback m w) :=
          (mul_nonneg hp.le gh).trans (sub_nonneg.mp hx)
        have h₁ : 0 ≤ position k (b+1) w := by
          rw [move_take m]
          exact add_nonneg h₀ (sub_nonneg.mpr gl)
        have ht : 120/((m:ℝ)+6) ≤ tick m (b+1) := by
          rw [tick_inc]
          exact le_add_of_nonneg_left (tick_nn _ _)
        have st := P.interior (show 1 ≤ k+1 by omega) hj hn hp.le hu.le gh gl ht
          (tick_lt hb) hx (admissible vl.range.1 vl.range.2 hn hj)
        rw [← move_take m,show tick m (b+1)-120/(m+6:ℝ) = tick m b by rw [tick_inc,add_sub_cancel_right]] at st
        exact (mix_mono hp.le hu.le (il fs (by omega) hb h₁) (ir fr hj (by omega) h₀)).trans st
      · have n : 0 < (m:ℝ)+6 := by positivity
        have h0 := mix_mono hp.le hu.le (cleared n vl hw) (cleared n vr hz)
        simp only [mix,mul_zero,add_zero] at h0
        exact h0.trans (add_nonneg (P.nonneg _ (tick_nn _ _) hx) (payment_nn n _))

theorem net_bound (cert : Certified) (hn : 120 ≤ (m:ℝ)+6) (C : Calibration 3 m) :
    net (m+6) (m+2) C.t ≤ 187/1000 := by
  obtain ⟨Q⟩ := cert.model
  have e : position (3+1) (m+2) ((m:ℝ)+2) = 0 := by
    unfold position
    push_cast
    ring
  have a := Q.walk hn C.valid C.fit le_rfl le_rfl (le_of_eq e.symm)
  rw [e] at a
  exact a.trans (Q.root (tick_nn _ _) (tick_lt le_rfl))

end
end Prophet58.Rebate
