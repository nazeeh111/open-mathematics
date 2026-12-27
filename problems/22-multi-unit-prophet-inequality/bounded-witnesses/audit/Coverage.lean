import Prophet58.HeightLaw
import Prophet58.MatchFixed

/-! The sufficient part of the coverage test with a cap on the input.
The right side of the test has a correction proportional to B*q - 1.
Its integral up to B times the mean is zero. We use the tail of a
constant to express this cancellation on the whole positive axis. -/

namespace Prophet58.Height.Certificate
noncomputable section
open MeasureTheory Set Filter IID

/-- A feasible coverage function indexed by remaining selections and
rejections. The two branches may depend on the full binary history. -/
inductive Rule : ℕ → ℕ → (ℝ → ℝ) → Prop
  | empty (b : ℕ) : Rule 0 b (fun _ => 0)
  | full (j : ℕ) : Rule j 0 (fun q => (j:ℝ)*q)
  | visit {j b : ℕ} {p : ℝ} {a d : ℝ → ℝ} (hp : p ∈ Icc (0:ℝ) 1)
      (take : Rule j (b+1) a) (pass : Rule (j+1) b d) :
      Rule (j+1) (b+1) (fun q => layer q p (1-p) + p*a q + (1-p)*d q)

variable {k m : ℕ} {C : ℝ → ℝ} {B r f : ℝ}

theorem Rule.zero (h : Rule k m C) : C 0 = 0 := by
  induction h with
  | empty => rfl
  | full => exact mul_zero _
  | visit hp _ _ ha hd =>
    simp only [layer,zero_mul,min_eq_right hp.1,ha,hd,mul_zero,add_zero]

theorem Rule.reward (h : Rule k m C) (L : Law) :
    Integrable (fun t => C (freq L t)) heights ∧
      (∫ t, C (freq L t) ∂heights) ≤ online L (k+m) k := by
  induction h with
  | empty b =>
    constructor
    · exact integrable_zero _ _ _
    · rw [integral_zero]
      exact online_nonnegative _ _ _
  | full j =>
    refine ⟨(freq_int L).const_mul (j:ℝ),?_⟩
    rw [integral_const_mul,freq_mean,Nat.add_zero,online_full L j j le_rfl]
  | @visit j b p a d hp _ _ ha hd =>
    have hq := sub_nonneg.mpr hp.2
    have hc := int_layer L hp.1 hq
    have u := ha.1.const_mul p
    have v := hd.1.const_mul (1-p)
    refine ⟨(hc.add u).add v,?_⟩
    have hu : Integrable (fun t => layer (freq L t) p (1-p) + p*a (freq L t)) heights :=
      hc.add u
    dsimp only
    rw [integral_add hu v,integral_add hc u,integral_const_mul,integral_const_mul]
    have e := row_value L (j+b+1) j hp.1 hq
    rw [show p+(1-p) = 1 by ring,one_mul] at e
    have i := mul_le_mul_of_nonneg_left ha.2 hp.1
    have l := mul_le_mul_of_nonneg_left hd.2 hq
    rw [show j+1+b=j+b+1 by omega] at l
    rw [show j+1+(b+1)=j+b+1+1 by omega]
    exact (add_le_add (add_le_add le_rfl i) l).trans e

theorem paid (h : Rule k m C) (hb : 1 ≤ B)
    (test : ∀ q ∈ Icc (0:ℝ) 1,
      r*Beta.capped q (k+m) k + f*(B*q-1) ≤ C q)
    (L : Law) (cap : Within B L) :
    r*prophet L (k+m) k ≤ online L (k+m) k := by
  let Z : ℝ → ℝ := fun _ => B * mean L
  have zi : Integrable Z L.μ := integrable_const _
  have zn : 0 ≤ᵐ[L.μ] Z :=
    Eventually.of_forall fun _ => mul_nonneg (zero_le_one.trans hb) L.positive.le
  have zt := tail_integrable zi zn
  have lo (t : ℝ) : r*Beta.capped (freq L t) (k+m) k +
      f*(B*freq L t-tail L Z t) ≤ C (freq L t) := by
    by_cases ht : t < B * mean L
    · have e : {x | t < Z x} = univ := eq_univ_of_forall fun _ => ht
      rw [tail,e,measureReal_univ_eq_one]
      exact test _ (freq_range L t)
    have a : ∀ᵐ x ∂L.μ, ¬ t < x :=
      cap.mono fun _ hx => not_lt.mpr (hx.trans (not_lt.mp ht))
    have b : L.μ {x | t < x} = 0 := by simpa only [ae_iff,not_not] using a
    have fq : freq L t = 0 := by simp [freq,tail,measureReal_def,b]
    have tz : tail L Z t = 0 := by simp [tail,Z,ht]
    have u := cap_range (q:=0) le_rfl zero_le_one (k+m) k
    have e : Beta.capped 0 (k+m) k = 0 :=
      le_antisymm (by simpa only [mul_zero] using u.2) u.1
    rw [fq,tz,h.zero,e,mul_zero,mul_zero,sub_zero,mul_zero,add_zero]
  have zi' : (∫ t, tail L Z t ∂heights) = B*mean L := by
    rw [tail_integral zi zn]
    simp [Z]
  have a := (prophet_integrable L (k+m) k).const_mul r
  have b := (freq_int L).const_mul B
  have c : Integrable (fun t => f * (B*freq L t-tail L Z t)) heights :=
    (b.sub zt).const_mul f
  obtain ⟨i,u⟩ := h.reward L
  have e := (integral_mono (a.add c) i lo).trans u
  simp only [Pi.add_apply] at e
  rw [integral_add a c,integral_const_mul,integral_const_mul,integral_sub b zt,
    integral_const_mul,freq_mean,zi',sub_self,mul_zero,add_zero] at e
  exact e

/-- The bound concerns the original infimum under the cap. The integrals
are expectations on independent draws, with the full policy supremum. -/
theorem sufficient (hk : 1 ≤ k) (hb : 1 ≤ B) (h : Rule k m C)
    (test : ∀ q ∈ Icc (0:ℝ) 1,
      r*Beta.capped q (k+m) k + f*(B*q-1) ≤ C q) :
    r ≤ cappedInf k (k+m) B := by
  obtain ⟨D,d⟩ := sample_exists hb
  apply le_csInf
  · exact ⟨_,⟨D.law,sample_within D d⟩,rfl⟩
  rintro _ ⟨L,rfl⟩
  change r ≤ score k (k+m) L.val
  rw [score_eq (by omega : k ≤ k+m)]
  refine (le_div_iff₀ ?_).mpr (paid h hb test L.val L.property)
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.succ_add]
    exact L.val.positive.trans_le (prophet_min _ _ _)

def trial (q : ℝ) := min (8/21:ℝ) q + (1-8/21)*q

theorem feasible : Rule 1 1 trial := by
  have h := Rule.visit (p:=(8/21:ℝ)) ⟨by norm_num,by norm_num⟩
    (Rule.empty 1) (Rule.full 1)
  simpa only [trial,layer,Nat.cast_one,mul_zero,add_zero,one_mul,
    show (8/21:ℝ) + (1-8/21) = 1 by norm_num,mul_one] using h

theorem two_draws : (7/8:ℝ) ≤ cappedInf 1 2 (9/2) := by
  apply sufficient (m:=1) (f:=1/126) (by decide : 1 ≤ 1) (by norm_num) feasible
  intro q _
  change 7/8*(q*(1+0)+(1-q)*(q*(1+0)+(1-q)*0)) +
    1/126*(9/2*q-1) ≤ min (8/21) q + (1-8/21)*q
  rcases le_total (8/21:ℝ) q with e|e
  · rw [min_eq_left e]
    linarith only [sq_nonneg (q-2/3)]
  · rw [min_eq_right e]
    linarith only [sq_nonneg (q-2/21)]

theorem uncorrected_fails :
    trial (2/21) < (7/8:ℝ)*Beta.capped (2/21) 2 1 := by
  norm_num [trial,Beta.capped,min_def]

/-! The one-choice, two-draw example in Remark 4.4. Parametrize the
cap by w = sqrt (2 - 1/B). The low and high parts of the coverage
surplus are nonnegative multiples of two perfect squares. -/

namespace Example
open Match
set_option maxHeartbeats 1600000

variable {w : ℝ}

def height (w : ℝ) := 1/(2-w^2)
def low (w : ℝ) := (2-w^2)/(1+w)
def high (w : ℝ) := 2-w
def rate (w : ℝ) := (high w + low w)/2
def ratio (w : ℝ) := (1+w)/(2*w)
def cover (w q : ℝ) := min (rate w) q + (1-rate w)*q

theorem range (hw : 1 < w) (hd : 0 < 2-w^2) :
    1 < height w ∧ 0 < low w ∧ low w < high w ∧ high w < 1 := by
  have h : 0 < 1+w := by linarith
  refine ⟨?_,div_pos hd h,?_,?_⟩
  · rw [height,lt_div_iff₀ hd]
    nlinarith
  · rw [low,div_lt_iff₀ h,high]
    nlinarith
  · unfold high
    linarith

theorem policy (hw : 1 < w) (hd : 0 < 2-w^2) : Rule 1 1 (cover w) := by
  obtain ⟨_,a,b,c⟩ := range hw hd
  have hp : rate w ∈ Icc (0:ℝ) 1 := by
    unfold rate
    constructor <;> linarith
  have h := Rule.visit hp (Rule.empty 1) (Rule.full 1)
  simpa only [cover,layer,Nat.cast_one,mul_zero,add_zero,one_mul,
    show rate w + (1-rate w) = 1 by ring,mul_one] using h

theorem lower (hw : 1 < w) (hd : 0 < 2-w^2) :
    ratio w ≤ cappedInf 1 2 (height w) := by
  have h : 0 < w := zero_lt_one.trans hw
  have v : 0 < 1+w := by positivity
  have u : 0 < ratio w := div_pos v (by positivity)
  apply sufficient (f:=ratio w * (low w)^2) (by decide : 1 ≤ 1)
    (range hw hd).1.le (policy hw hd)
  intro q _
  have e : Beta.capped q 2 1 = 2*q-q^2 := by
    change q*(1+0)+(1-q)*(q*(1+0)+(1-q)*0) = _
    ring
  rw [e,cover,← sub_nonneg]
  rcases le_total (rate w) q with a|a
  · rw [min_eq_left a]
    refine le_trans (mul_nonneg u.le (sq_nonneg (q-high w))) (le_of_eq ?_)
    unfold ratio rate height high low
    field_simp [h.ne',v.ne',hd.ne']
    ring
  · rw [min_eq_right a]
    refine le_trans (mul_nonneg u.le (sq_nonneg (q-low w))) (le_of_eq ?_)
    unfold ratio rate height high low
    field_simp [h.ne',v.ne',hd.ne']
    ring

def offer (hw : 1 < w) (hd : 0 < 2-w^2) : Offer where
  s := 1-low w
  q := w-1
  h := height w-1
  zero_pos := sub_pos.mpr hw
  inside := by
    have h := (range hw hd).2.2.1
    unfold high at h
    linarith
  below := sub_lt_self _ (range hw hd).2.1
  premium := sub_pos.mpr (range hw hd).1

theorem normalize (hw : 1 < w) (hd : 0 < 2-w^2) :
    mean (offer hw hd).law = 1 := by
  have a : 0 < 1+w := by linarith
  rw [Offer.moment]
  dsimp only [offer,height,low]
  field_simp [a.ne',hd.ne']
  ring

theorem bounded (hw : 1 < w) (hd : 0 < 2-w^2) :
    Within (height w) (offer hw hd).law := by
  have a := (range hw hd).1
  unfold Within
  rw [normalize,mul_one]
  change ∀ᵐ x ∂(offer hw hd).μ, x ≤ height w
  unfold Offer.μ
  simp only [ae_add_measure_iff]
  refine ⟨⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure ?_ _⟩,
    Measure.ae_smul_measure ?_ _⟩ <;> simp [offer] <;> linarith

theorem actual (F : Offer) (hm : mean F.law = 1) :
    online F.law 2 1 = 1+F.q := by
  have u : F.value 1 (0+1) = 1 := by
    rw [Offer.value,online_full _ _ _ le_rfl,hm]
    norm_num
  have a : 1 ≤ 1+F.h := le_add_of_nonneg_right F.premium.le
  change F.value (1+1) (0+1) = _
  rw [F.bellman 1 0]
  dsimp only
  rw [F.value_zero,u,add_zero,add_zero,max_eq_right zero_le_one,max_self,max_eq_left a]
  rw [F.moment] at hm
  linarith only [hm]

theorem money (hw : 1 < w) (hd : 0 < 2-w^2) :
    score 1 2 (offer hw hd).law = ratio w := by
  have h : 0 < w := by linarith
  have v : 0 < 1+w := by linarith
  let F := offer hw hd
  have hp : 0 < prophet F.law 2 1 := F.law.positive.trans_le (prophet_min F.law 1 0)
  have miss_one (x : ℝ) : miss 1 1 x = x^2 := by
    rw [more 0 0,nil,full,Nat.cast_one]
    ring
  change score 1 2 F.law = _
  rw [score_eq (by decide : 1 ≤ 2),div_eq_iff hp.ne',actual F (normalize hw hd),
      F.layers 1 1,miss_one,miss_one,Nat.cast_one]
  dsimp only [F,offer,height,low,ratio]
  field_simp [h.ne',v.ne',hd.ne']
  ring

theorem exact_param (hw : 1 < w) (hd : 0 < 2-w^2) :
    cappedInf 1 2 (height w) = ratio w :=
  le_antisymm ((cap_upper (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) (bounded hw hd)).trans
    (money hw hd).le) (lower hw hd)

theorem formula (hb : 1 < B) :
    cappedInf 1 2 B = (1 + Real.sqrt (2-1/B)) / (2 * Real.sqrt (2-1/B)) := by
  have hp : 0 < B := zero_lt_one.trans hb
  have h : 1 < 2-1/B := by
    have a : 1/B < 1 := (div_lt_iff₀ hp).mpr (by linarith)
    linarith
  let x := Real.sqrt (2-1/B)
  have s : x^2 = 2-1/B := Real.sq_sqrt (zero_lt_one.trans h).le
  have hx : 1 < x := by nlinarith [show 0 ≤ x from Real.sqrt_nonneg _]
  have a : 2-x^2 = 1/B := by rw [s]; ring
  have e : height x = B := by rw [height,a,one_div,one_div,inv_inv]
  have g := exact_param hx (by rw [a]; positivity)
  rw [e] at g
  exact g

end Example

end
end Prophet58.Height.Certificate

#print axioms Prophet58.Height.Certificate.Rule.zero
#print axioms Prophet58.Height.Certificate.Rule.reward
#print axioms Prophet58.Height.Certificate.paid
#print axioms Prophet58.Height.Certificate.sufficient
#print axioms Prophet58.Height.Certificate.feasible
#print axioms Prophet58.Height.Certificate.two_draws
#print axioms Prophet58.Height.Certificate.uncorrected_fails
#print axioms Prophet58.Height.Certificate.Example.range
#print axioms Prophet58.Height.Certificate.Example.policy
#print axioms Prophet58.Height.Certificate.Example.lower
#print axioms Prophet58.Height.Certificate.Example.normalize
#print axioms Prophet58.Height.Certificate.Example.bounded
#print axioms Prophet58.Height.Certificate.Example.actual
#print axioms Prophet58.Height.Certificate.Example.money
#print axioms Prophet58.Height.Certificate.Example.exact_param
#print axioms Prophet58.Height.Certificate.Example.formula
