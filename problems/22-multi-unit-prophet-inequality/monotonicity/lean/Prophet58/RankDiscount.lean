import Prophet58.RankBranch

/-! A discount for one unit of whichever budget is currently smaller
makes the squared density a supermartingale. -/
namespace Prophet58.Rank
noncomputable section

def disc (m : ℝ) := 1-1/(m-1)^2

variable {m y p w z d r : ℝ}

theorem disc_pos (hm : 3 ≤ m) : 0 < disc m := by
  rw [disc,sub_pos,div_lt_iff₀ (by nlinarith : 0 < (m-1)^2)]
  nlinarith

theorem disc_small (m : ℝ) : disc m ≤ 1 :=
  sub_le_self _ (by positivity)

theorem Rule.shift_bound (a : Rule m y p w z d r) (hm : 3 ≤ m) :
    (m-1)*r ≤ down p r ∧ down p r ≤ up p r ∧ 0 ≤ down p r := by
  refine ⟨?_,?_,a.down_nn (by linarith only [hm])⟩
  · unfold down
    linarith only [a.bound]
  · unfold up down
    linarith only [a.hr]

theorem Rule.squares (a : Rule m y p w z d r) (hm : 3 ≤ m) :
    mix p (disc m*(up p r)^2) ((down p r)^2) ≤ 1 ∧
    mix p ((up p r)^2) (disc m*(down p r)^2) ≤ 1 := by
  obtain ⟨e,b,z₀⟩ := a.shift_bound hm
  have pos : 0 < (m-1)^2 := by nlinarith only [hm]
  have small : r^2 ≤ 1/(m-1)^2*(down p r)^2 := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ pos,mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith only [hm]) a.hr) e 2
  have big := small.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ z₀ b 2) (show 0 ≤ 1/(m-1)^2 by positivity))
  have u : mix p ((up p r)^2) ((down p r)^2) = 1+p*(1-p)*r^2 := by
    unfold mix up down
    ring
  have hp := a.hp.le
  have hq := sub_nonneg.mpr a.hq.le
  unfold mix at u
  unfold mix disc
  constructor
  · linarith only [u,mul_le_mul_of_nonneg_left big hp,sq_nonneg (p*r)]
  · linarith only [u,mul_le_mul_of_nonneg_left small hq,sq_nonneg ((1-p)*r)]

def bank (m E : ℝ) (j : ℕ) := E/(disc m)^j

theorem bank_mono (hm : 3 ≤ m) {E : ℝ} (he : 0 ≤ E) {i j : ℕ} (h : i ≤ j) :
    bank m E i ≤ bank m E j :=
  div_le_div_of_nonneg_left he (pow_pos (disc_pos hm) _)
    (pow_le_pow_of_le_one (disc_pos hm).le (disc_small m) h)

theorem bank_base (hm : 3 ≤ m) {E : ℝ} (he : 0 ≤ E) (j : ℕ) : E ≤ bank m E j := by
  simpa [bank] using bank_mono hm he (Nat.zero_le j)

theorem Rule.allowance (a : Rule m y p w z d r) (hm : 3 ≤ m)
    (j b : ℕ) {E B : ℝ} (he : 0 ≤ E) (hb : 0 ≤ B) :
    mix p (bank m ((up p r)^2*E+B) (min j (b+1)))
      (bank m ((down p r)^2*E+B) (min (j+1) b)) ≤ bank m (E+B) (min (j+1) (b+1)) := by
  have hp := a.hp.le
  have hq := a.hq.le
  have pc := disc_pos hm
  have cb := mul_le_of_le_one_left hb (disc_small m)
  rcases le_total j b with u|u
  · rw [min_eq_left (by omega : j+1 ≤ b+1),min_eq_left (by omega : j ≤ b+1)]
    apply le_trans (mix_mono hp hq le_rfl
      (bank_mono hm (add_nonneg (mul_nonneg (sq_nonneg (down p r)) he) hb) (min_le_left (j+1) b)))
    have c := mul_le_mul_of_nonneg_right (a.squares hm).1 he
    unfold bank mix
    rw [show ((up p r)^2*E+B)/(disc m)^j =
        disc m*((up p r)^2*E+B)/(disc m)^(j+1) by rw [pow_succ (disc m) j];field_simp;ring]
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold mix at c
    linarith only [c,mul_le_mul_of_nonneg_left cb hp]
  rw [min_eq_right (by omega : b+1 ≤ j+1),min_eq_right (by omega : b ≤ j+1)]
  apply le_trans (mix_mono hp hq
    (bank_mono hm (add_nonneg (mul_nonneg (sq_nonneg (up p r)) he) hb) (min_le_right j (b+1))) le_rfl)
  have c := mul_le_mul_of_nonneg_right (a.squares hm).2 he
  unfold bank mix
  rw [show ((down p r)^2*E+B)/(disc m)^b =
      disc m*((down p r)^2*E+B)/(disc m)^(b+1) by rw [pow_succ (disc m) b];field_simp;ring]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold mix at c
  linarith only [c,mul_le_mul_of_nonneg_left cb (sub_nonneg.mpr hq)]

end
end Prophet58.Rank
