import Prophet58.ChannelYoung
import Prophet58.PairProfile
import Prophet58.PairJump

/-! A rational envelope for the one-step displacement on a whole
slab. At the junction with the constant part, use a full unit jump. -/
namespace Prophet58.Channel
noncomputable section
open Real Set
set_option maxHeartbeats 1200000

def time (u : Stage) := (u.tick:ℝ)/T
def allowance (c : ℕ) := (1+2*(c:ℝ))/size
def gate (u : Stage) := (u.jump:ℝ)/S
def arg (u : Stage) (d : Instance) := (u.arg d:ℝ)/T

def Slow (c : ℕ) (t g : ℝ) := ∃ X ∈ Icc (0:ℝ) 1,
    t-allowance c ≤ X ∧ g ≤ 1-X+X*log X

variable {u v : Stage} {d : Instance} {X y t g z : ℝ}

theorem time_limit (hu : u.allowed d = true) :
    time u ∈ Icc (0:ℝ) 1 := by
  rw [Stage.allowed,decide_eq_true_eq] at hu
  exact ⟨div_nonneg (Nat.cast_nonneg _) T_pos.le,
    (div_le_one T_pos).mpr (Nat.cast_le.mpr hu.1)⟩

theorem arg_eq (h : 800*(1+2*d.cap) ≤ u.tick) :
    arg u d = time u - allowance d.cap := by
  rw [arg,Stage.arg,Nat.cast_sub h,time,allowance]
  push_cast
  norm_num [T,size]
  ring

theorem arg_log (h : u.allowed d = true) (hr : 0 < arg u d) :
    log (arg u d) ≤ -(u.log:ℝ)/S := by
  rw [Stage.allowed,decide_eq_true_eq] at h
  have ha : (0:ℝ) ≤ (u.log:ℝ)/S := div_nonneg (Nat.cast_nonneg _) S_pos.le
  have hb : (u.log:ℝ)/S < 256 := by
    rw [div_lt_iff₀ S_pos]
    exact_mod_cast h.2.1
  rw [neg_div]
  apply Pair.rational_log ha hb hr
  have v : (u.arg d:ℝ)*(256*(S:ℝ)+u.log)^128 ≤ (T:ℝ)*(256*(S:ℝ)-u.log)^128 := by
    have l := h.2.2.2.1
    have e : (↑(256*S-u.log:ℕ):ℝ) = 256*(S:ℝ)-u.log := by
      rw [Nat.cast_sub h.2.1.le]
      push_cast
      rfl
    rw [← e]
    exact_mod_cast l
  have hs := S_pos
  rw [arg,show (256:ℝ)+(u.log:ℝ)/S = (256*S+u.log:ℝ)/S by field_simp,
    show (256:ℝ)-(u.log:ℝ)/S = (256*S-u.log:ℝ)/S by field_simp,
    div_pow,div_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ T_pos,mul_comm _ (T:ℝ)]
  exact v

theorem arg_gate (h : u.allowed d = true) :
    1-arg u d*(1+(u.log:ℝ)/S) ≤ gate u := by
  rw [Stage.allowed,decide_eq_true_eq] at h
  have e := (Nat.cast_le (α:=ℝ)).mpr h.2.2.2.2.1
  push_cast at e
  unfold arg gate
  have hS := S_pos
  have hT := T_pos
  rw [sub_le_comm]
  apply le_of_mul_le_mul_left _ (mul_pos hT hS)
  rw [mul_sub,mul_one,mul_assoc (T:ℝ) _ ((u.jump:ℝ)/S),mul_div_cancel₀ _ hS.ne']
  rw [show (T:ℝ)*S*((u.arg d:ℝ)/T*(1+(u.log:ℝ)/S)) =
      (u.arg d:ℝ)*(S+u.log) by field_simp]
  linarith only [e]

theorem gate_line (h : u.allowed d = true) (hp : 0 < X) :
    1-X+arg u d*log X ≤ gate u := by
  have a := arg_gate h
  have hu : 0 ≤ arg u d := div_nonneg (Nat.cast_nonneg _) T_pos.le
  rcases hu.eq_or_lt with e|e
  · rw [← e] at a ⊢
    linarith only [a,hp]
  have t := log_le_sub_one_of_pos (div_pos hp e)
  rw [log_div hp.ne' e.ne'] at t
  have f := mul_le_mul_of_nonneg_right t e.le
  rw [sub_mul (X/_),div_mul_cancel₀ _ e.ne'] at f
  have c := mul_le_mul_of_nonneg_left (arg_log h e) e.le
  rw [neg_div] at c
  linarith only [a,f,c]

theorem gate_one (h : u.allowed d = true)
    (a : u.tick ≤ 800*(1+2*d.cap)) : 1 ≤ gate u := by
  have e := arg_gate h
  rw [arg,Stage.arg,Nat.sub_eq_zero_of_le a,Nat.cast_zero,zero_div,zero_mul,sub_zero] at e
  exact e

theorem mix_gate (h : u.allowed d = true) (k : v.allowed d = true)
    (lt : u.tick < v.tick) (guard : 800*(1+2*d.cap) ≤ u.tick ∨ v.jump=S)
    (hs : Slow d.cap ((1-t)*time u+t*time v) g) (ht : t ∈ Icc (0:ℝ) 1) :
    g ≤ (1-t)*gate u+t*gate v := by
  obtain ⟨x,hx,l,r⟩ := hs
  have down : log x ≤ 0 := log_nonpos hx.1 hx.2
  have eg : g ≤ 1 := by
    linarith only [r,hx.1,mul_nonpos_of_nonneg_of_nonpos hx.1 down]
  by_cases f : 800*(1+2*d.cap) ≤ u.tick
  · have q := f.trans lt.le
    have a : (1-t)*arg u d+t*arg v d ≤ x := by
      rw [arg_eq f,arg_eq q]
      linarith only [l]
    rcases hx.1.eq_or_lt with z|z
    · have p := mul_nonneg (sub_nonneg.mpr ht.2)
        (show 0 ≤ arg u d from div_nonneg (Nat.cast_nonneg _) T_pos.le)
      have w := mul_nonneg ht.1
        (show 0 ≤ arg v d from div_nonneg (Nat.cast_nonneg _) T_pos.le)
      have m := mul_le_mul_of_nonneg_left (arg_gate h) (sub_nonneg.mpr ht.2)
      have n := mul_le_mul_of_nonneg_left (arg_gate k) ht.1
      have i : (1-t)*arg u d = 0 := by linarith only [a,z,p,w]
      have j : t*arg v d = 0 := by linarith only [a,z,p,w]
      rw [mul_sub,mul_one,← mul_assoc,i,zero_mul,sub_zero] at m
      rw [mul_sub,mul_one,← mul_assoc,j,zero_mul,sub_zero] at n
      linarith only [m,n,eg]
    have m := mul_le_mul_of_nonneg_left (gate_line h z) (sub_nonneg.mpr ht.2)
    have n := mul_le_mul_of_nonneg_left (gate_line k z) ht.1
    linarith only [r,m,n,mul_le_mul_of_nonpos_right a down]
  · have x := mul_le_mul_of_nonneg_left
      (gate_one h (le_of_not_ge f)) (sub_nonneg.mpr ht.2)
    have e : gate v=1 := by rw [gate,guard.resolve_left f,div_self S_pos.ne']
    rw [e]
    linarith only [x,eg]

theorem exp_step {m : ℕ} (hz : 0 ≤ z) :
    1+((m:ℝ)+1)*z^(m+2)-((m:ℝ)+2)*z^(m+1) ≤
      1-z^(m+2)+z^(m+2)*log (z^(m+2)) := by
  rcases hz.eq_or_lt with e|e
  · rw [←e];simp
  have a := log_le_sub_one_of_pos (inv_pos.mpr e)
  rw [log_inv] at a
  have b := mul_le_mul_of_nonneg_left a e.le
  rw [mul_sub,mul_inv_cancel₀ e.ne'] at b
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat,pow_succ _ (m+1)]
  linarith only [mul_le_mul_of_nonneg_left b
    (show 0 ≤ ((m:ℝ)+2)*z^(m+1) by positivity)]

theorem slow_step {m b c : ℕ} (hm : size ≤ m+2) (hy : 0 ≤ y)
    (hb : y ≤ (m:ℝ)+2) (hr : (b:ℝ)-2*c ≤ feedback m y) :
    Slow c (((b:ℝ)+1)/(m+2:ℝ)) (1+feedback m y-y) := by
  obtain ⟨z,hz,e,f⟩ := Pair.chart m hy hb
  rw [f] at hr
  rw [f,e]
  refine ⟨z^(m+2),⟨pow_nonneg hz.1 _,pow_le_one₀ hz.1 hz.2⟩,?_,exp_step hz.1⟩
  have a : (size:ℝ) ≤ m+2 := by exact_mod_cast hm
  have l : (1+2*(c:ℝ))/((m:ℝ)+2) ≤ allowance c :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num [size]) a
  apply le_trans (sub_le_sub le_rfl l)
  rw [← sub_div,div_le_iff₀ (by positivity)]
  linarith only [hr,pow_nonneg hz.1 (m+2)]

end
end Prophet58.Channel
