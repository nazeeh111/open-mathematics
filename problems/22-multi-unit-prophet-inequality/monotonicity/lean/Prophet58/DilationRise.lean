import Prophet58.ChannelMargin

/-! The lifted ordinate is monotone between arbitrary dates.
The face at a knot can carry a discontinuity in the lift. -/
namespace Prophet58.Dilation
noncomputable section
open Channel Set
set_option maxHeartbeats 1400000

variable {m : Meta} {k : ℕ} {F : ℝ → Face} {s t H : ℝ}

theorem derivative_nn (w : Walk m k F) (hk : 0 < k)
    (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 ≤ heightAt (F t).d x := by
  obtain ⟨e,d⟩ := w.law t ht
  have j : Slow m.cap (F t).time 0 := by
    have a : 0 ≤ allowance m.cap :=
      div_nonneg (by positivity) (Nat.cast_nonneg _)
    refine ⟨1,⟨zero_le_one,le_rfl⟩,?_,by simp⟩
    rw [e]
    exact (sub_le_self t a).trans ht.2
  have v := d.2.2.2 x 0 0 le_rfl ⟨le_rfl,zero_le_one⟩ (fun _ => j)
  simp only [power,zero_mul,zero_pow (Nat.succ_ne_zero _),mul_zero,add_zero] at v
  exact nonneg_of_mul_nonneg_right v (sq_pos_of_pos (mesh_pos hk))

theorem increment (w : Walk m k F) (hk : 0 < k) (_p : 0 < H)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (e : s ≤ t)
    (l : t-s ≤ 1/H) (x : ℝ) :
    amount (F s) H x ≤ amount (F t) H x := by
  have r := w.ordered s hs t ht e
  have a := r.height x
  rw [(w.law s hs).1,(w.law t ht).1] at a
  have y := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr r.lift)
  have z := mul_nonneg (sub_nonneg.mpr e) (derivative_nn w hk ht x)
  unfold amount
  simp only [div_eq_mul_inv] at y ⊢
  linarith only [y,z,a]

theorem monotone (w : Walk m k F) (hk : 0 < k) (p : 0 < H)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (e : s ≤ t)
    (x : ℝ) : amount (F s) H x ≤ amount (F t) H x := by
  obtain ⟨n,g⟩ := exists_nat_gt ((t-s)*H)
  have l := (lt_div_iff₀ p).mpr g
  clear g
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_div] at l
    exact False.elim (not_lt_of_ge (sub_nonneg.mpr e) l)
  | succ n ih =>
    rw [Nat.cast_succ,add_div] at l
    rcases le_or_gt (t-s) (1/H) with a|a
    · exact increment w hk p hs ht e a x
    have b : s ≤ s+1/H := le_add_of_nonneg_right (by positivity)
    have c : s+1/H ≤ t := by linarith only [a]
    have q := show s+1/H ∈ Icc (0:ℝ) 1 from ⟨hs.1.trans b,c.trans ht.2⟩
    exact (increment w hk p hs q b (by linarith) x).trans
      (ih q c (by linarith only [l]))

theorem start_le (w : Walk m k F) (hk : 0 < k) (p : 0 < H)
    (ht : t ∈ Icc (0:ℝ) 1) :
    amount (F t) H (center m) ≤
      m.zone.scaleX * (micro m.height + micro m.slope / H) := by
  apply (monotone w hk p ht ⟨zero_le_one,le_rfl⟩ ht.2 _).trans
  rw [mul_add,← mul_div_assoc]
  exact add_le_add w.endValue.2.1 (div_le_div_of_nonneg_right w.endValue.2.2 p.le)

end
end Prophet58.Dilation
