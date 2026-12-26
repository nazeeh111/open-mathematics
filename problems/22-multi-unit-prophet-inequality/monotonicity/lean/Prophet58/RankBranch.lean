import Prophet58.PairJump
import Prophet58.Calibrated

/-! The old marks on a word are reweighted together. A rejection can
also introduce one new mark. The formulas include a clipped visit. -/
namespace Prophet58.Rank
noncomputable section
open Real

def debit (y p : ℝ) := min 1 (y / (1-p))
def jump (y p w : ℝ) := (y-w) / (1-p)
def factor (m y p w : ℝ) := jump y p w / (m-y)

def up (p r : ℝ) := 1+(1-p)*r
def down (p r : ℝ) := 1-p*r

structure Rule (m y p w z d r : ℝ) : Prop where
  hp : 0 < p
  hq : p < 1
  hy : 0 ≤ y
  hu : y ≤ m
  hd : 0 ≤ d
  he : d ≤ 1
  hr : 0 ≤ r
  bound : (m-(1-p))*r ≤ 1
  sj : (m-y)*up p r = m-w
  rj : (m-y)*down p r = m-z-d
  gm : 0 ≤ (m-y)*r
  gu : (m-y)*r ≤ 1
  cases : d=1 ∨ (w=0 ∧ z=0)

variable {m y p w z d r : ℝ}

theorem Rule.up_nn (a : Rule m y p w z d r) : 0 ≤ up p r :=
  add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr a.hq.le) a.hr)

theorem Rule.down_nn (a : Rule m y p w z d r) (hm : 1 ≤ m) : 0 ≤ down p r := by
  unfold down
  linarith only [a.bound,mul_nonneg (sub_nonneg.mpr hm) a.hr]

theorem Rule.balance (a : Rule m y p w z d r) : y = p*w+(1-p)*(z+d) := by
  have x := a.sj
  have t := a.rj
  unfold up at x
  unfold down at t
  linear_combination -p*x - (1-p)*t

theorem average (p r : ℝ) : mix p (up p r) (down p r) = 1 := by
  unfold mix up down
  ring

theorem Rule.shifts (a : Rule m y p w z d r) :
    w = y-(1-p)*((m-y)*r) ∧ z+d = y+p*((m-y)*r) := by
  have x := a.sj
  have t := a.rj
  unfold up at x
  unfold down at t
  constructor
  · linear_combination x
  · linear_combination t

theorem normal {M : ℝ} (hm : 2 ≤ M) (hy : 0 ≤ y) (hu : y ≤ M)
    (hp : 0 < p) (hq : p < 1) (hd : 0 ≤ d) (he : d ≤ 1) (hw : 0 ≤ w)
    (hc : d=1 ∨ (w=0 ∧ z=0))
    (bal : y=p*w+(1-p)*(z+d)) (hg : 0 ≤ z+d-w)
    (hb : M*(z+d-w) ≤ M-w) :
    Rule M y p w z d (factor M y p w) := by
  have pos : 0 < 1-p := sub_pos.mpr hq
  have j : jump y p w = z+d-w := by
    rw [jump,div_eq_iff pos.ne']
    linarith only [bal]
  have a : (M-(1-p))*(z+d-w) ≤ M-y := by linarith only [hb,bal]
  have r : 0 ≤ factor M y p w := by
    rw [factor,j]
    exact div_nonneg hg (sub_nonneg.mpr hu)
  have x : (M-y)*factor M y p w = z+d-w ∧
      (M-(1-p))*factor M y p w ≤ 1 := by
    rw [factor,j]
    rcases hu.eq_or_lt with h|h
    · have e : z+d-w = 0 := by
        linarith only [hg,a,h,mul_nonneg hg
          (show 0 ≤ M-(1-p)-1 by linarith only [hp,hm])]
      simp [e]
    have t := sub_pos.mpr h
    rw [mul_div_cancel₀ _ t.ne',← mul_div_assoc,div_le_iff₀ t,one_mul]
    exact ⟨rfl,a⟩
  refine ⟨hp,hq,hy,hu,hd,he,r,x.2,?_,?_,?_,?_,hc⟩
  · unfold up
    linear_combination (1-p)*x.1 - bal
  · unfold down
    linear_combination -p*x.1 - bal
  · rw [x.1]
    exact hg
  · rw [x.1]
    apply le_of_mul_le_mul_left _ (show 0 < M by linarith only [hm])
    linarith only [hb,hw]

theorem step_rule {m : ℕ} (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2)
    (hp : 0 < p) (hq : p < 1) (hw : 0 ≤ w) (hw' : w ≤ (m:ℝ)+2)
    (hr : y = req p w (feedback m w) ∨ (y ≤ 1-p ∧ w = 0 ∧ feedback m w = 0)) :
    Rule (m+2) y p w (feedback m w) (debit y p) (factor (m+2) y p w) := by
  have a : 0 < 1-p := sub_pos.mpr hq
  have b : (2:ℝ) ≤ m+2 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  rcases hr with e|⟨v,rfl,_⟩
  · have hn : 0 ≤ feedback m w := by
      obtain ⟨t,ht,_,f⟩ := Pair.chart m hw hw'
      rw [f]
      have := ht.1
      positivity
    have f : debit y p=1 := by
      apply min_eq_left
      rw [le_div_iff₀ a,one_mul,e,req]
      exact le_add_of_nonneg_left (add_nonneg (mul_nonneg hp.le hw) (mul_nonneg a.le hn))
    rw [f]
    refine normal b hy hu hp hq zero_le_one le_rfl hw (.inl rfl) ?_ ?_ ?_
    · unfold req mix at e
      linarith only [e]
    · rw [add_comm]
      exact Pair.jump hw hw'
    obtain ⟨t,ht,j,f⟩ := Pair.chart m hw hw'
    have h := mul_le_of_le_one_right (pow_nonneg ht.1 (m+1)) ht.2
    rw [f,j,pow_succ t (m+1)]
    have z := mul_le_mul_of_nonneg_left h
      (show 0 ≤ ((m:ℝ)+2)*(m+1) by positivity)
    linarith only [z]
  · have e : debit y p = y/(1-p) := min_eq_right (by rwa [div_le_iff₀ a,one_mul])
    have c := div_nonneg hy a.le
    have l : y/(1-p) ≤ 1 := by rwa [div_le_iff₀ a,one_mul]
    rw [feedback_zero,e]
    refine normal b hy hu hp hq c l le_rfl (.inr ⟨rfl,rfl⟩) ?_ ?_ ?_
    · rw [mul_zero,zero_add,zero_add,mul_div_cancel₀ _ a.ne']
    · simpa using c
    · simpa only [zero_add,sub_zero] using mul_le_of_le_one_right (show 0 ≤ (m:ℝ)+2 by positivity) l

end
end Prophet58.Rank
