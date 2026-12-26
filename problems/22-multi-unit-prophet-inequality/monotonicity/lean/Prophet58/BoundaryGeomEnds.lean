import Prophet58.BoundaryGeomPile

/-! Equality under the constant action and a pointwise upper bound
on the remaining contribution of the geometric blocks. -/
namespace Prophet58.Geom
noncomputable section

variable {q w : ℝ} {h : ℕ → ℝ} {f g a : ℝ → ℝ} (hq : 0 ≤ q) (hu : q < 1)
include hq hu

theorem restart (hw : 0 ≤ w) (x t : ℝ) :
    q*average q w (call (x-(1-q)*w)) t + (1-q)*call (x+q*w) t =
    average q w (call x) t := by
  have k := (sum_average hq hu hw (call_inc x) t).summable
  unfold average
  rw [k.tsum_eq_zero_add,add_comm,← tsum_mul_left]
  congr 1
  · simp only [mass,jump,call,Nat.cast_zero,zero_mul,pow_zero,sub_zero,mul_one]
    rw [show x+q*w+t=x+(t+w*q) by ring]
  apply tsum_congr
  intro i
  simp only [call,mass,jump,pow_succ,Nat.cast_succ]
  rw [show x-(1-q)*w+(t+w*(q-i*(1-q))) =
    x+(t+w*(q-((i:ℝ)+1)*(1-q))) by ring]
  ring

private theorem blocks_eq (hw : ∀ b, 0 ≤ h (b+1)) (b : ℕ)
    (hf : Increasing f) (hg : Increasing g) (ha : Increasing a)
    (hedge : ∀ t, q*f t + (1-q)*g t = a t) :
    q*pile q h b f + (1-q)*pile q h b g = pile q h b a := by
  induction b generalizing f g a with
  | zero => exact hedge 0
  | succ b ih =>
    simp only [pile]
    apply ih (average_inc hq hu (hw b) hf)
      (average_inc hq hu (hw b) hg) (average_inc hq hu (hw b) ha)
    intro t
    have r := ((sum_average hq hu (hw b) hf t).mul_left q).add
      ((sum_average hq hu (hw b) hg t).mul_left (1-q))
    apply r.unique
    convert sum_average hq hu (hw b) ha t using 1
    funext i
    dsimp only
    rw [← hedge]
    ring

theorem constant (hw : ∀ b, 0 ≤ h (b+1)) (b : ℕ) (x : ℝ) :
    q*frozen q h (b+1) (x-(1-q)*h (b+1)) +
    (1-q)*frozen q h b (x+q*h (b+1)) = frozen q h (b+1) x := by
  simp only [frozen,pile]
  exact blocks_eq hq hu hw b (average_inc hq hu (hw b) (call_inc _)) (call_inc _)
    (average_inc hq hu (hw b) (call_inc _)) (restart hq hu (hw b) x)

private theorem upper (hw : ∀ b, 0 ≤ h (b+1)) (hs : ∀ b, h (b+1) ≤ 1)
    (b : ℕ) (hf : Increasing f) : pile q h b f ≤ f (b*q) := by
  induction b generalizing f with
  | zero => simp only [pile,Nat.cast_zero,zero_mul,le_refl]
  | succ b ih =>
    apply (ih (average_inc hq hu (hw b) hf)).trans
    have z := (mass_one hq hu).mul_right (f ((↑(b+1:ℕ):ℝ)*q))
    rw [one_mul] at z
    refine hasSum_le ?_ (sum_average hq hu (hw b) hf _) z
    intro i
    apply mul_le_mul_of_nonneg_left _ (mass_nn hq hu _)
    apply hf.mono
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu.le))) (hw b)).trans
      (mul_le_of_le_one_left hq (hs b)))

theorem ceiling (hw : ∀ b, 0 ≤ h (b+1)) (hs : ∀ b, h (b+1) ≤ 1)
    (b : ℕ) (x : ℝ) : frozen q h b x ≤ max 0 (x+b*q) :=
  upper hq hu hw hs b (call_inc x)

end
end Prophet58.Geom
