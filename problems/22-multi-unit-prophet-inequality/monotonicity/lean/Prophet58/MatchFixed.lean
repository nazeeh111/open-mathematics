import Prophet58.MatchComplete

/-! A single fixed three-point law can have a strictly rising ratio
at all steps above capacity. The bounds below use only the recursion
for the capped count. -/

namespace Prophet58.Match
noncomputable section
open MeasureTheory IID Real Set

variable {k r : ℕ} {s : ℝ}

theorem lower_poly (hs : 0 ≤ s) (ht : s ≤ 1) (k r : ℕ) :
    (1-k*s)*coef k r ≤ poly k r s := by
  induction k generalizing r with
  | zero => rw [coef_zero,poly,mul_zero]
  | succ k ih =>
    induction r with
    | zero =>
      rw [coef_full,poly,Nat.cast_succ]
      have e : 0 ≤ ((k:ℝ)+1)*s*((k:ℝ)+1) := by positivity
      linarith only [e]
    | succ r ir =>
      have i := mul_le_mul_of_nonneg_left (ih (r+1)) (sub_nonneg.mpr ht)
      have x : 0 ≤ k*s^2*coef k (r+1) := by unfold coef; positivity
      rw [coef_step,poly,Nat.cast_succ]
      rw [Nat.cast_succ] at ir
      linarith only [i,x,ir]

theorem next_poly (hs : 0 ≤ s) (ht : s ≤ 1) (k r : ℕ) :
    poly k (r+1) s ≤ k*poly k r s := by
  induction k with
  | zero => rw [poly,poly,mul_zero]
  | succ k ih =>
    have u : (1-s)*poly k r s ≤ poly (k+1) r s := by
      cases r with
      | zero =>
        rw [poly,show poly k 0 s=(k:ℝ) by cases k <;> simp [poly]]
        linarith only [mul_nonneg hs (Nat.cast_nonneg (α := ℝ) k)]
      | succ r =>
        conv_rhs => rw [poly]
        exact le_add_of_nonneg_right (poly_range hs ht _ _).1
    have f := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ht)
    have g := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) k)
    rw [poly,Nat.cast_succ]
    linarith only [f,g]

theorem next_miss (hs : 0 ≤ s) (ht : s ≤ 1) (k r : ℕ) :
    miss k (r+1) s ≤ k*s*miss k r s := by
  rw [factor,factor,pow_succ s (r+1)]
  linarith only [mul_le_mul_of_nonneg_left (next_poly hs ht k r)
    (mul_nonneg (pow_nonneg hs (r+1)) hs)]

theorem high_small (hk : 0 < k) (hs : 0 < s) (hb : k*s ≤ 1/12) : s ≤ 1/12 := by
  have v : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact (le_mul_of_one_le_left hs.le v).trans hb

theorem miss_positive (hk : 0 < k) (hs : 0 < s) (hb : k*s ≤ 1/12) (r : ℕ) :
    0 < miss k r s := by
  rw [factor]
  have st : s ≤ 1 := by linarith only [high_small hk hs hb]
  exact mul_pos (pow_pos hs _) (lt_of_lt_of_le
    (mul_pos (by linarith only [hb] : 0 < 1-k*s) (coef_pos k r hk))
    (lower_poly hs.le st k r))

theorem square_loss (hk : 0 < k) (hs : 0 < s) (hb : k*s ≤ 1/12) (hr : 0 < r) :
    0 < miss k r (s^2) ∧ miss k r (s^2) ≤ s/10*miss k r s := by
  have u := high_small hk hs hb
  have st : s ≤ 1 := by linarith only [u]
  have sqt : s^2 ≤ s := by rw [sq]; exact mul_le_of_le_one_right hs.le st
  have m := (mul_le_mul_of_nonneg_left sqt (Nat.cast_nonneg (α := ℝ) k)).trans hb
  refine ⟨miss_positive hk (pow_pos hs _) m r,?_⟩
  have v : s^(r+1) ≤ s^2 := pow_le_pow_of_le_one hs.le st (by omega)
  have f : s^(r+1) ≤ s/10*(1-k*s) := by
    refine v.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hb hs.le,mul_le_mul_of_nonneg_left u hs.le,hs]
  have a := upper (sq_nonneg s) (sqt.trans st) k r
  have t := mul_le_mul_of_nonneg_left f
    (mul_nonneg (coef_pos _ r hk).le (pow_nonneg hs.le (r+1)))
  have p := mul_le_mul_of_nonneg_left (lower_poly hs.le st k r)
    (show 0 ≤ s/10*s^(r+1) by positivity)
  have w : (s^2)^(r+1)=(s^(r+1))^2 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [w] at a
  rw [factor k r s]
  linarith only [p,t,a]

namespace Offer
variable (F : Offer)

/-- The expected sum of the best k observations, integrated over
the two constant parts of the tail function. -/
theorem layers (k r : ℕ) :
    prophet F.law (k+r) k = k*(1+F.h)-miss k r F.q-F.h*miss k r F.s := by
  let a := Beta.capped (1-F.q) (k+r) k
  let b := Beta.capped (1-F.s) (k+r) k
  have x (t : ℝ) (ht : 0 ≤ t) : Beta.capped (freq F.law t) (k+r) k =
      (a-b)*above 1 t+b*above (1+F.h) t := by
    rw [F.freq_eq ht]
    by_cases l : t < 1
    · have h := l.trans (lt_add_of_pos_right 1 F.premium)
      simp [above,indicator,l,h,a]
    by_cases h : t < 1+F.h
    · simp [above,indicator,l,h,b]
    simp [above,indicator,l,h,Ternary.zero_capped]
  have e : prophet F.law (k+r) k =
      ∫ t, (a-b)*above 1 t+b*above (1+F.h) t ∂heights := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact x t (le_of_lt ht)
  rw [e,integral_add ((above_calc 1).1.const_mul _) ((above_calc (1+F.h)).1.const_mul _),
    integral_const_mul,integral_const_mul,(above_calc 1).2,(above_calc (1+F.h)).2,
    max_eq_left (show (0:ℝ) ≤ 1 from zero_le_one),
    max_eq_left (add_nonneg zero_le_one F.premium.le)]
  unfold a b miss
  ring

def regret (k r : ℕ) := prophet F.law (k+r) k - online F.law (k+r) k

theorem regret_eq (price : k*(F.q+F.h*F.s) ≤ F.h) (law : F.q=F.s^2) (r : ℕ) :
    F.regret k r = F.s*miss k r F.s-miss k r (F.s^2) := by
  have a := F.high_only price law k r le_rfl
  unfold loss value at a
  rw [regret,layers,law]
  linarith only [a]

variable (hk : 0 < k) (hb : k*F.s ≤ 1/12)
  (price : k*(F.q+F.h*F.s) ≤ F.h) (law : F.q=F.s^2)

include hk hb price law in
theorem size_regret (hr : 0 < r) :
    0 < F.regret k r ∧ 9/10*F.s*miss k r F.s ≤ F.regret k r ∧
      F.regret k r ≤ F.s*miss k r F.s := by
  obtain ⟨l,h⟩ := square_loss hk F.pos hb hr
  rw [F.regret_eq price law]
  exact ⟨by linarith only [l,h], by linarith only [h],by linarith only [l]⟩

include hk hb price law in
theorem contracts (hr : 0 < r) :
    F.regret k (r+1) ≤ 10*k*F.s/9*F.regret k r := by
  have u := (F.size_regret hk hb price law hr).2.1
  have p := (F.size_regret hk hb price law (Nat.succ_pos r)).2.2
  have c := mul_le_mul_of_nonneg_left (next_miss F.pos.le F.below.le k r) F.pos.le
  have d := mul_le_mul_of_nonneg_left u (mul_nonneg (Nat.cast_nonneg k) F.pos.le)
  linarith only [p,c,d]

include hk hb in
theorem larger (r : ℕ) :
    prophet F.law (k+r) k ≤ prophet F.law (k+(r+1)) k := by
  have h : (k:ℝ)*F.q ≤ 1/12 :=
    (mul_le_mul_of_nonneg_left F.inside.le (Nat.cast_nonneg k)).trans hb
  have small (x : ℝ) (p : 0 < x) (q : x < 1) (l : k*x ≤ 1/12) :
      miss k (r+1) x ≤ miss k r x := (next_miss p.le q.le k r).trans
        (mul_le_of_le_one_left (miss_positive hk p l r).le (by linarith only [l]))
  rw [F.layers,F.layers]
  exact sub_le_sub (sub_le_sub le_rfl (small _ F.zero_pos (F.inside.trans F.below) h))
    (mul_le_mul_of_nonneg_left (small _ F.pos F.below hb) F.premium.le)

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem ratio_gap (hk : 0 < k) (r : ℕ) :
    1 - ratio ν F.law (k+r) k = F.regret k r / prophet F.law (k+r) k := by
  have g := income_pos F.law hk (show k ≤ k+r by omega)
  rw [ratio_eq ν F.law (by omega),regret,sub_div,div_self g.ne']

include hk hb price law in
theorem fixed_bound (hr : 0 < r) :
    0 < 1-ratio ν F.law (k+(r+1)) k ∧
    1-ratio ν F.law (k+(r+1)) k ≤
      10*k*F.s/9*(1-ratio ν F.law (k+r) k) := by
  have e := (F.size_regret hk hb price law (Nat.succ_pos r)).1
  have g := income_pos F.law hk (show k ≤ k+r by omega)
  have u := F.larger hk hb r
  rw [F.ratio_gap ν hk,F.ratio_gap ν hk,← mul_div_assoc]
  exact ⟨div_pos e (g.trans_le u),(div_le_div_of_nonneg_left e.le g u).trans
    (div_le_div_of_nonneg_right (F.contracts hk hb price law hr) g.le)⟩

end Offer

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

def exampleLaw (hk : 0 < k) (hs : 0 < s) (hb : k*s ≤ 1/12) : Offer where
  s := s
  q := s^2
  h := 11*k*s^2/10
  zero_pos := pow_pos hs _
  inside := by
    rw [sq]
    exact mul_lt_of_lt_one_right hs (by linarith only [high_small hk hs hb])
  below := by linarith only [high_small hk hs hb]
  premium := by positivity

theorem fixed (hk : 0 < k) (hs : 0 < s) (hb : k*s ≤ 1/12)
    {n : ℕ} (hn : k < n) :
    let F := (exampleLaw hk hs hb).law
    0 < 1-ratio ν F (n+1) k ∧ 1-ratio ν F (n+1) k ≤
      10*k*s/9*(1-ratio ν F n k) ∧ ratio ν F n k < ratio ν F (n+1) k := by
  let F := exampleLaw hk hs hb
  have e : k*(F.q+F.h*F.s) ≤ F.h := by
    change k*(s^2+(11*k*s^2/10)*s) ≤ 11*k*s^2/10
    have p : 0 ≤ k*s^2 := by positivity
    linarith only [mul_le_mul_of_nonneg_right hb p,p]
  have u := F.fixed_bound hk hb e rfl ν (show 0 < n-k by omega)
  have f : F.s=s := rfl
  rw [f,← Nat.add_assoc,Nat.add_sub_of_le hn.le] at u
  have pos := u.1.trans_le u.2
  have a : 0 < 10*k*s/9 := by positivity
  have l : 10*k*s/9 < 1 := by linarith only [hb]
  have w := pos_of_mul_pos_right pos a.le
  exact ⟨u.1,u.2,(sub_lt_sub_iff_left 1).mp (u.2.trans_lt (mul_lt_of_lt_one_left w l))⟩

end
end Prophet58.Match
