import Prophet58.Reference

/-!
Closed forms for the two stopped suffixes when the rejection budget
equals two. The identities are polynomial after clearing a single
geometric difference. They include the zero-length boundary.
-/

namespace Prophet58.Second
noncomputable section
open Real

theorem ones (a b s : ℝ) (k : ℕ) : edge a b s k 1 = a^k * exp (-s) := by
  induction k with
  | zero => simp [edge]
  | succ k ih =>
    rw [edge_step,ih,edge_idle,pow_succ]
    ring

theorem twos (a b s : ℝ) (k : ℕ) :
    edge a b s k 2 = a^k * (exp (-s)^2+k*b*exp (-s)) := by
  induction k with
  | zero =>
    rw [edge]
    norm_num
    rw [show -(s*2) = -s + -s by ring,exp_add]
    ring
  | succ k ih =>
    rw [edge_step,ih,ones,Nat.cast_succ,pow_succ]
    ring

theorem geom_one (q a b : ℝ) (k : ℕ) :
    (exp (-b)-a)*edge q a b 1 k =
      q*(exp (-b)^(k+1)-exp (-b)*a^k) := by
  induction k with
  | zero => simp [edge]
  | succ k ih =>
    rw [edge_step,edge_stop,← Nat.cast_succ,mul_comm (-b),Real.exp_nat_mul,
      pow_succ a k,pow_succ (exp (-b)) (k+1)]
    simp only [Nat.succ_eq_add_one] at *
    linear_combination a * ih

theorem geom_two (q a b : ℝ) (k : ℕ) :
    (exp (-b)-a)^2*edge q a b 2 k =
      q^2*(exp (-b)^(k+2)-((k:ℝ)+1)*exp (-b)^2*a^k+
       k*exp (-b)*a^(k+1)) := by
  induction k with
  | zero => simp [edge]
  | succ k ih =>
    rw [edge_step]
    have h := geom_one q a b (k+1)
    rw [Nat.cast_succ,pow_succ a (k+1),pow_succ a k,pow_succ (exp (-b)) (k+2)]
    rw [show k+1+1=k+2 by rfl,pow_succ a k] at h
    rw [pow_succ a k] at ih
    linear_combination a * ih + q * (exp (-b)-a) * h

theorem discount {a : ℝ} (ha : 0 < a) (hb : a < 1) (u : ℝ) :
    exp (-forcePrice a u) = a+(1-a)*exp (-u) := by
  rw [forcePrice,neg_neg,exp_log]
  exact add_pos ha (mul_pos (sub_pos.mpr hb) (exp_pos _))

theorem demand (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (s u z A : ℝ) (hz : exp (-(a*s)) = z) (hu : a+(1-a)*exp (-u) = A) :
    (A-a)^2 * stoppedMoment a s (forcePrice a u) k 2 =
    (A-a)^2 * (a^k * (z^2+k*(1-a)*z)) +
      (1-a)^2*(A^(k+2)-(k+1:ℝ)*A^2*a^k + k*A*a^(k+1)) := by
  have e := geom_two (1-a) a (forcePrice a u) k
  rw [discount ha hb,hu] at e
  rw [stoppedMoment,mul_add,twos,hz,e]

theorem choose_price (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    exp (-(a*(log x/a))) = 1/x := by
  rw [mul_div_cancel₀ _ ha.ne',exp_neg,exp_log hx,one_div]

end
end Prophet58.Second
