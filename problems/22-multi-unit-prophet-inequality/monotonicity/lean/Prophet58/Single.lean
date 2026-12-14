import Prophet58.Ternary

/-! An unconditional adjacent comparison when exactly one rejection
is available at the longer horizon. All quantities are evaluated at
the level of the original infima. -/

namespace Prophet58
noncomputable section
open Real MeasureTheory

theorem full_prophet (L : Law) (n k : ℕ) (hn : n ≤ k) :
    prophet L n k = n*mean L := by
  simp only [prophet,Beta.enough _ n k hn,integral_const_mul,freq_mean]

theorem full_val (k : ℕ) : val (k+1) (k+1) = 1 := by
  have h : ∀ L, online L (k+1) (k+1) / prophet L (k+1) (k+1) = 1 := by
    intro L
    rw [online_full L _ _ le_rfl,full_prophet L _ _ le_rfl]
    exact div_self (mul_pos (by positivity) L.positive).ne'
  obtain ⟨L⟩ := unit_member
  exact le_antisymm ((val_upper L k k).trans_eq (h L)) (val_lower fun l => (h l).ge)

theorem nearly_full (x : ℝ) (n : ℕ) :
    Beta.capped x (n+1) n = ((n:ℝ)+1)*x-x^(n+1) := by
  induction n with
  | zero => simp [Beta.capped]
  | succ n ih =>
    rw [Beta.capped,ih,Beta.enough x _ _ le_rfl,Nat.cast_succ,pow_succ x (n+1)]
    ring

namespace Ternary
variable (D : Ternary)

theorem q_le : D.q ≤ 1 := sub_le_self _ D.pos.le

theorem r_le : D.r ≤ 1 := sub_le_self _ (by linarith [D.pos])

theorem power_lower {i N : ℕ} (hs : (N:ℝ)*D.p = 1/4) (hi : i ≤ N) :
    1/2 ≤ D.r^i ∧ 3/4 ≤ D.q^i := by
  have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ N) D.pos.le
  have hr := one_add_mul_le_pow (a := -(2*D.p)) (by linarith [D.small]) i
  have hq := one_add_mul_le_pow (a := -D.p) (by linarith [D.small]) i
  unfold r q
  rw [sub_eq_add_neg,sub_eq_add_neg]
  constructor <;> linarith

/-- Expected cost of omitting one offer with i observations available. -/
def discard (i : ℕ) := (1+3*D.r^i)/2

theorem online_discard {N : ℕ} (hs : (N:ℝ)*D.p = 1/4) (n : ℕ) (hn : n+1 ≤ N) :
    online D.law (n+1) n = (n+1:ℝ)*mean D.law - D.discard (n+1) := by
  induction n with
  | zero =>
    rw [online,D.first_moment,discard,pow_one,Nat.cast_zero]
    unfold q r
    ring
  | succ n ih =>
    have hl : 1 ≤ D.discard (n+1) := by
      unfold discard
      linarith [(D.power_lower hs (show n+1 ≤ N by omega)).1]
    have hu : D.discard (n+1) ≤ 2 := by
      unfold discard
      linarith [pow_le_one₀ (n := n+1) D.r_nonneg D.r_le]
    rw [D.bellman,ih (by omega),online_full D.law (n+1) (n+1) le_rfl,Nat.cast_succ]
    dsimp only
    rw [max_eq_right (by linarith only [hl]),max_eq_right (by linarith only [hl]),
      max_eq_left (by linarith only [hu])]
    rw [D.first_moment]
    unfold discard q r
    rw [pow_succ _ (n+1)]
    ring

def gap (n : ℕ) := (1 + D.r^n)/2 - D.q^n
def diff (n : ℕ) := (1 - D.r^n)/2

theorem gap_step (n : ℕ) :
    D.gap (n+1) = D.q * D.gap n + D.p * D.diff n := by
  unfold gap diff q r
  rw [pow_succ,pow_succ]
  ring

theorem diff_step (n : ℕ) :
    D.diff (n+1) = D.q * D.diff n + D.p * (D.gap n + D.q^n) := by
  unfold gap diff q r
  rw [pow_succ]
  ring

/-- Retain the degree-two term in the symmetric power difference.
The slightly weaker q^n in place of q^(n-2) avoids any division. -/
theorem pair_bound (n : ℕ) :
    (n:ℝ)*((n:ℝ)-1)*D.p^2*D.q^n/2 ≤ D.gap n ∧
    n*D.p*D.q^n ≤ D.diff n ∧ 0 ≤ D.gap n := by
  induction n with
  | zero => norm_num [gap,diff]
  | succ n ih =>
    have hp := D.pos.le
    have hq := D.q_nonneg
    have h := pow_nonneg hq n
    have ax := mul_le_mul_of_nonneg_left ih.1 hq
    have bx := mul_le_mul_of_nonneg_left ih.2.1 hp
    have ay := mul_le_mul_of_nonneg_left ih.2.1 hq
    have by' := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left ih.2.2 : D.q^n ≤ D.gap n+D.q^n) hp
    have hn : (0:ℝ) ≤ n := by positivity
    have e := sub_nonneg.mpr D.q_le
    rw [D.gap_step,D.diff_step,Nat.cast_succ,pow_succ D.q n]
    refine ⟨?_,?_,add_nonneg (mul_nonneg hq ih.2.2)
      (mul_nonneg hp ((mul_nonneg (mul_nonneg hn hp) h).trans ih.2.1))⟩
    · linarith only [ax,bx,mul_nonneg (mul_nonneg (mul_nonneg hn (sq_nonneg D.p)) h) e]
    · linarith only [ay,by',mul_nonneg (mul_nonneg hp h) e]


theorem additive {n : ℕ} (hs : (n+2:ℝ)*D.p = 1/4) :
    online D.law (n+2) (n+1) + 3/256 ≤ prophet D.law (n+2) (n+1) := by
  have hs' : ((n+2:ℕ):ℝ)*D.p = 1/4 := by push_cast; exact hs
  have b := (D.pair_bound (n+2)).1
  have c := (D.power_lower hs' (le_refl (n+2))).2
  have a : (0:ℝ) ≤ n := by positivity
  have d : 1/8 ≤ (n+1:ℝ)*D.p := by linarith only [hs,mul_nonneg a D.pos.le]
  have e := mul_le_mul_of_nonneg_left
    (mul_le_mul d c (by norm_num) (by positivity)) (show 0 ≤ (n+2:ℝ)*D.p from by rw [hs]; norm_num)
  nth_rw 1 [hs] at e
  rw [D.online_discard hs' _ le_rfl,D.first_moment,
      D.layers,nearly_full,nearly_full]
  unfold discard
  unfold gap at b
  push_cast at b ⊢
  linarith only [b,e]

def witness (n : ℕ) : Ternary where
  p := 1/(4*(n+2:ℝ))
  pos := by positivity
  small := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ (n:ℝ) by positivity]

theorem witness_param (n : ℕ) : (n+2:ℝ)*(witness n).p = 1/4 := by
  change _ * (1/(4*(n+2:ℝ))) = _
  have h : 0 < (n+2:ℝ) := by positivity
  field_simp
  ring

end Ternary

theorem one_rejection (n : ℕ) :
    1/(1000*(n+1:ℝ))*√((n+1:ℝ)/(n+2:ℝ)) ≤
     val (n+1) (n+1) - val (n+1) (n+2) := by
  let D := Ternary.witness n
  have he := D.additive (Ternary.witness_param n)
  have hp := prophet_min D.law (n+1) n
  have hv := val_upper D.law (n+1) n
  have ht : 0 < prophet D.law (n+2) (n+1) := D.law.positive.trans_le hp
  have hu : prophet D.law (n+2) (n+1) ≤ (n+2:ℝ)*2 := by
    apply le_trans (prophet_max D.law (n+2) (n+1))
    push_cast
    exact mul_le_mul_of_nonneg_left
      (by rw [D.first_moment]; linarith only [D.r_le,D.q_le]) (by positivity)
  have ha : √((n+1:ℝ)/(n+2:ℝ)) ≤ 1 := by
    rw [sqrt_le_one,div_le_iff₀ (by positivity)]
    linarith
  have hb : 1/(1000*(n+1:ℝ)) * prophet D.law (n+2) (n+1) ≤ 3/256 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hu,show (0:ℝ) ≤ n by positivity]
  rw [full_val]
  refine (mul_le_of_le_one_right (by positivity) ha).trans ?_
  apply le_sub_comm.mpr
  exact hv.trans ((div_le_iff₀ ht).mpr (by linarith only [he,hb]))

end
end Prophet58
