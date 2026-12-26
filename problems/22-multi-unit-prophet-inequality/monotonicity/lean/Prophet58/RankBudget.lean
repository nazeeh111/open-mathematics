import Prophet58.RankTail
import Prophet58.RankDiscount

/-! One upper risk for the conditional cost of the posterior law.
The two positive free parameters will balance the two square bounds. -/
namespace Prophet58.Rank
noncomputable section
set_option maxHeartbeats 1200000

def risk (m b y E h l : ℝ) (t : ℕ) :=
  ((y-b)^2+t+l^2)/(2*l) + (bank m (E+b) t-2*(m-y+b)+m+m*h^2)/(2*h)

variable {m b y E h l p w z d r : ℝ}

theorem end_le (hm : 3 ≤ m) (hb : 0 ≤ b) (he : 0 ≤ E)
    (hh : 0 < h) (hl : 0 < l) (t : ℕ) :
    target m b y E h ≤ risk m b y E h l t := by
  unfold target risk
  apply add_le_add
  · rw [le_div_iff₀ (by positivity : 0 < 2*l)]
    linarith only [linear_abs (y-b) l,Nat.cast_nonneg (α:=ℝ) t]
  exact div_le_div_of_nonneg_right
    (by linarith only [bank_base hm (add_nonneg he hb) t]) (by positivity)

theorem Rule.spatial (a : Rule m y p w z d r) (B : ℝ) :
    mix p ((w-B)^2) ((z+d-B)^2) ≤ (y-B)^2 + p*(1-p) := by
  have e : ((m-y)*r)^2 ≤ 1 := by nlinarith only [a.gm,a.gu]
  have v : 0 ≤ p*(1-p) := mul_nonneg a.hp.le (sub_nonneg.mpr a.hq.le)
  obtain ⟨t,u⟩ := a.shifts
  rw [mix,t,u]
  linarith only [mul_le_of_le_one_right v e]

theorem Rule.budget (a : Rule m y p w z d r) (j n : ℕ) :
    mix p ((min j (n+1):ℕ):ℝ) ((min (j+1) n:ℕ):ℝ) + p*(1-p) ≤
      ((min (j+1) (n+1):ℕ):ℝ) := by
  unfold mix
  rw [show min (j+1) (n+1) = min j n+1 by omega,Nat.cast_succ]
  rcases le_total j n with t|t
  · rw [min_eq_left t,min_eq_left (show j ≤ n+1 by omega)]
    have le : ((min (j+1) n:ℕ):ℝ) ≤ j+1 := by exact_mod_cast min_le_left (j+1) n
    linarith only [sq_nonneg p,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr a.hq.le)]
  rw [min_eq_right t,min_eq_right (show n ≤ j+1 by omega)]
  have le : ((min j (n+1):ℕ):ℝ) ≤ n+1 := by exact_mod_cast min_le_right j (n+1)
  linarith only [sq_nonneg (1-p),mul_le_mul_of_nonneg_left le a.hp.le]

theorem Rule.together (a : Rule m y p w z d r) (hm : 3 ≤ m) (j n : ℕ)
    (hb : 0 ≤ b) (he : 0 ≤ E) (hh : 0 < h) (hl : 0 < l) :
    mix p (risk m b w ((up p r)^2*E) h l (min j (n+1)))
      (risk m b (z+d) ((down p r)^2*E) h l (min (j+1) n)) ≤
      risk m b y E h l (min (j+1) (n+1)) := by
  have x := a.spatial b
  have y₀ := a.budget j n
  have q := a.allowance hm j n he hb
  unfold risk
  rw [mix_add]
  apply add_le_add
  · unfold mix at x y₀ ⊢
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [x,y₀]) (by positivity)
  unfold mix at q ⊢
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [q,a.balance]) (by positivity)

theorem advance (m b z E h l : ℝ) (j : ℕ) :
    risk m b z (E+1) h l j = risk m (b+1) (z+1) E h l j := by
  unfold risk bank
  ring

theorem positive_energy (M : ℕ) (v : Vec) : 0 ≤ energy M v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end
end Prophet58.Rank
