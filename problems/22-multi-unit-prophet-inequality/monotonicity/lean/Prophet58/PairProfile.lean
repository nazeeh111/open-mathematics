import Prophet58.Feedback
import Prophet58.PriceTwo
import Prophet58.PairGrid

/-! The profile is an elementary upper bound on the jump for a
prescribed lower bound on the state following a rejection. -/
namespace Prophet58.Pair
noncomputable section
open Real

theorem log_ratio {u : ℝ} (h : 0 ≤ u) (hu : u < 1) :
    2*u ≤ log ((1+u)/(1-u)) := by
  have d : 0 < 1-u := sub_pos.mpr hu
  let x := u/(1-u)
  have a := Second.log_big (show 0 ≤ x by unfold x; positivity)
  have b : 1+2*x = (1+u)/(1-u) := by
    unfold x
    field_simp
    ring
  rw [← b]
  refine le_trans ?_ a
  rw [Second.lowlog,mul_add]
  have e : x*(2/(1+x))=2*u := by
    have p : 0 ≤ x := by unfold x; positivity
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    unfold x
    field_simp
    ring
  rw [e]
  exact le_add_of_nonneg_right (by unfold x; positivity)

theorem rational_log {z r : ℝ} (hz : 0 ≤ z) (hu : z < 256)
    (hr : 0 < r) (h : r*(256+z)^128 ≤ (256-z)^128) :
    log r ≤ -z := by
  have p : 0 < 256-z := by linarith
  have a := log_ratio (show 0 ≤ z/256 by positivity) (by linarith)
  rw [show (1+z/256)/(1-z/256)=(256+z)/(256-z) by field_simp, log_div (by positivity) p.ne'] at a
  have b := log_le_log (by positivity) h
  rw [log_mul hr.ne' (by positivity),log_pow,log_pow] at b
  push_cast at b
  linarith only [a,b]

def profile (x : ℝ) := 1-x+x*log x

theorem profile_anti {x r : ℝ} (hr : 0 < r) (hl : r ≤ x) (hx : x ≤ 1) :
    profile x ≤ profile r := by
  have p : 0 < x := hr.trans_le hl
  have a := log_le_sub_one_of_pos (show 0 < x/r by positivity)
  rw [log_div p.ne' hr.ne'] at a
  have b := mul_le_mul_of_nonneg_left a hr.le
  rw [mul_sub r _ 1,mul_div_cancel₀ _ hr.ne'] at b
  have c := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (log_nonpos p.le hx)
  unfold profile
  linarith only [b,c]

theorem profile_upper (M : ℕ) {d : ℝ} (hd : 0 < d) :
    1+((M:ℝ)+1)*d^(M+2)-((M:ℝ)+2)*d^(M+1) ≤ profile (d^(M+2)) := by
  have a := log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [log_inv] at a
  have b := mul_le_mul_of_nonneg_left a hd.le
  rw [mul_sub d,mul_inv_cancel₀ hd.ne'] at b
  have c := mul_le_mul_of_nonneg_left b (show 0 ≤ ((M:ℝ)+2)*d^(M+1) by positivity)
  rw [profile,log_pow,pow_succ d (M+1)]
  push_cast
  linarith only [c]

theorem jump_nonneg (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ 1+((m:ℝ)+1)*d^(m+2)-((m:ℝ)+2)*d^(m+1) := by
  induction m with
  | zero => norm_num; nlinarith [sq_nonneg (d-1)]
  | succ m ih =>
    rw [Nat.cast_succ,pow_succ d (m+2),pow_succ d (m+1)]
    rw [pow_succ d (m+1)] at ih
    have a := mul_nonneg (show 0 ≤ ((m:ℝ)+2)*d^(m+1) by positivity) (sq_nonneg (1-d))
    linarith only [a,ih]

def tick (n : ℕ) : ℝ := (n:ℝ)/1024
def quant (z : ℕ) : ℝ := (z:ℝ)/S

def allowed (i delta : ℕ) (g : ℝ) : Prop :=
  ∀ z : ℕ, z < 256*S →
    (i-delta)*(256*S+z)^128 ≤ 1024*(256*S-z)^128 →
      g ≤ 1-(1+quant z)*tick (i-delta)

theorem log_tick {n z : ℕ} (hn : 0 < n) (hz : z < 256*S)
    (hc : n*(256*S+z)^128 ≤ 1024*(256*S-z)^128) :
    log (tick n) ≤ -quant z := by
  have hs : (0:ℝ) < S := by norm_num [S]
  have u : (z:ℝ) < 256*S := by exact_mod_cast hz
  have a : (n:ℝ)*(256*S+z)^128 ≤ 1024*(256*S-z:ℝ)^128 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast [Nat.cast_sub hz.le] at h
    exact h
  refine rational_log (by unfold quant; positivity)
    (by unfold quant; rwa [div_lt_iff₀ hs]) (by unfold tick; positivity) ?_
  unfold quant tick
  rw [show (256:ℝ)+z/S=(256*S+z)/S by field_simp,
    show (256:ℝ)-z/S=(256*S-z)/S by field_simp,div_pow,div_pow]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity),div_mul_eq_mul_div,
      div_le_iff₀ (by norm_num)]
  rwa [mul_comm _ 1024]

theorem profile_gate (i delta m : ℕ) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (h : tick (i-delta) ≤ d^(m+2)) :
    allowed i delta (1+(m+1:ℝ)*d^(m+2)-(m+2:ℝ)*d^(m+1)) := by
  intro z hz hc
  rcases eq_or_ne (i-delta) 0 with e|e
  · rw [e,tick,Nat.cast_zero,zero_div,mul_zero,sub_zero]
    have a := mul_le_of_le_one_right (pow_nonneg hd (m+1)) hu
    rw [pow_succ d (m+1)]
    linarith only [a,pow_nonneg hd (m+1),mul_le_mul_of_nonneg_left a
      (Nat.cast_nonneg (α := ℝ) m)]
  have n := Nat.pos_of_ne_zero e
  have p : 0 < tick (i-delta) := by unfold tick; positivity
  have hpos : 0 < d := lt_of_le_of_ne hd (by
    rintro rfl
    simp at h
    exact (not_le.mpr p) h)
  refine (profile_upper m hpos).trans ((profile_anti p h (pow_le_one₀ hd hu)).trans ?_)
  have l := log_tick n hz hc
  unfold profile
  linarith only [mul_le_mul_of_nonneg_left l p.le]

end
end Prophet58.Pair
