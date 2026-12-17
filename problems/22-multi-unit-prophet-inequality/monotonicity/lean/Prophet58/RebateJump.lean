import Prophet58.RebateEncode
import Prophet58.PairJump

/-! Passage from the integer jump certificate to every move in a
space-time cell. -/
namespace Prophet58.Rebate
noncomputable section
open Real

def ratio (u : ℕ) := (u:ℝ)/(120*16)
def arg (u : Jump) := (u.z:ℝ)/scale

variable {m b i j t r : ℕ} {u : Jump} {d N w : ℝ}

theorem argument (h : u.allowed r = true) (hr : 0 < ratio r) :
    log (ratio r) ≤ -arg u := by
  rw [Jump.allowed,decide_eq_true_eq] at h
  have ha : (0:ℝ) ≤ arg u := div_nonneg (Nat.cast_nonneg _) scale_pos.le
  have hb : arg u < 256 := by
    rw [arg,div_lt_iff₀ scale_pos]
    exact_mod_cast h.2.1
  apply Pair.rational_log ha hb hr
  have v : (r:ℝ)*(256*(scale:ℝ)+u.z)^128 ≤ 120*16*(256*(scale:ℝ)-u.z)^128 := by
    have l := h.2.2.1
    unfold B H at l
    have e : (↑(256*scale-u.z:ℕ):ℝ) = 256*(scale:ℝ)-u.z := by
      rw [Nat.cast_sub h.2.1.le]
      push_cast
      rfl
    rw [← e]
    exact_mod_cast l
  have h₁ := scale_pos
  rw [arg,ratio,show (256:ℝ)+(u.z:ℝ)/scale = (256*scale+u.z:ℝ)/scale by field_simp,
    show (256:ℝ)-(u.z:ℝ)/scale = (256*scale-u.z:ℝ)/scale by field_simp,
    div_pow,div_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  rw [mul_comm _ (120*16)]
  exact v

theorem jump_price (h : u.allowed r = true) :
    16*(1-ratio r*(1+arg u)) ≤ length u.g := by
  rw [Jump.allowed,decide_eq_true_eq] at h
  have e : (120:ℝ)*16*scale ≤ 120*16*u.g+r*(scale+u.z:ℝ) := by
    have t := h.2.2.2
    unfold B H at t
    exact_mod_cast t
  norm_num [length,ratio,arg,scale] at e ⊢
  linarith only [e]

theorem jump_space (h : u.allowed r = true) (hd : 0 ≤ d) (hu : d ≤ 1)
    (hr : ratio r ≤ d^(m+2)) :
    16*(1+((m:ℝ)+1)*d^(m+2)-((m:ℝ)+2)*d^(m+1)) ≤ length u.g := by
  apply le_trans _ (jump_price h)
  rcases eq_or_ne r 0 with e|e
  · have q := pow_le_pow_of_le_one hd hu (show m+1 ≤ m+2 by omega)
    have z := mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ m+1 by positivity)
    rw [e,ratio,Nat.cast_zero,zero_div,zero_mul]
    linarith only [z,pow_nonneg hd (m+1)]
  have p : 0 < ratio r := by have := Nat.pos_of_ne_zero e;unfold ratio;positivity
  have x : 0 < d := hd.lt_of_ne (by
    intro z
    rw [← z,zero_pow (by omega : m+2 ≠ 0)] at hr
    exact (not_lt.mpr hr) p)
  have a := (Pair.profile_upper m x).trans
    (Pair.profile_anti p hr (pow_le_one₀ hd hu))
  unfold Pair.profile at a
  linarith only [a,mul_le_mul_of_nonneg_left (argument h p) p.le]

theorem clock_lower (hn : 120 ≤ N) (hp : 0 ≤ d) (hu : w ≤ N*d)
    (hj : j ≤ 4) (ht : (t:ℝ) ≤ b*(120/N))
    (hi : (↑(i-1:ℕ):ℝ) ≤ 16*(w-b+5-j:ℝ)) : ratio (clock t j i) ≤ d := by
  let c := (5-j)*H-(i-1)
  have l : (5-j)*H ≤ c+(i-1) := by unfold c;omega
  have e : (5-j:ℝ)*16 ≤ (c:ℝ)+(↑(i-1:ℕ):ℝ) := by
    rw [← show (↑(5-j:ℕ):ℝ) = 5-j by rw [Nat.cast_sub (by omega)];push_cast;rfl]
    unfold H at l
    exact_mod_cast l
  have n : 0 < N := by linarith
  rw [← mul_div_assoc,le_div_iff₀ n] at ht
  rw [clock]
  change ratio (H*t-c) ≤ d
  rcases le_total c (H*t) with h|h
  · rw [ratio,Nat.cast_sub h,Nat.cast_mul,div_le_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_right _ n
    have s := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) c)
    norm_num [H]
    linarith only [ht,hi,s,e,hu]
  simpa only [Nat.sub_eq_zero_of_le h,ratio,Nat.cast_zero,zero_div] using hp

theorem gate (h : u.allowed (clock t j i) = true) (hw : 0 ≤ w) (hb : w ≤ (m:ℝ)+2)
    (hn : 120 ≤ (m:ℝ)+6) (hj : j ≤ 4) (ht : (t:ℝ) ≤ b*(120/(m+6:ℝ)))
    (hi : (↑(i-1:ℕ):ℝ) ≤ 16*(feedback m w-b+5-j:ℝ)) :
    16*(1+feedback m w-w) ≤ length u.g := by
  obtain ⟨d,hd,e,f⟩ := Pair.chart _ hw hb
  rw [f,e]
  apply jump_space h hd.1 hd.2
  have p := pow_nonneg hd.1 (m+2)
  exact clock_lower hn p (by linarith only [f,p]) hj ht hi

end
end Prophet58.Rebate
