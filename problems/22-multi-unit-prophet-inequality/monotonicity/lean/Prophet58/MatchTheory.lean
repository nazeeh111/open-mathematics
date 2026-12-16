import Prophet58.MatchEstimate
import Prophet58.Selections
import Prophet58.Single
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! The coefficient at a run of initial rejections distinguishes
one slot from all larger numbers of slots in the divisible case. -/
namespace Prophet58.Match
noncomputable section

theorem coef_one (r : ℕ) : coef 1 r = 1 := by
  simp only [coef,Nat.add_comm 1 r,Nat.choose_self,Nat.cast_one]

theorem coef_ratio (k u : ℕ) :
    coef (k+1) u*k=coef k u*(k+u+1:ℝ) := by
  have e := Nat.choose_mul_succ_eq (k+u) (u+1)
  rw [show k+u+1-(u+1)=k by omega,show k+u+1=k+1+u by omega] at e
  unfold coef
  rw [show (k:ℝ)+u+1=(k:ℝ)+1+u by ring]
  exact_mod_cast e.symm

theorem elementary {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b : ℕ) :
    x^b*(x+b*y) ≤ x*(x+y)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    have a := mul_nonneg (pow_nonneg hx b) (mul_nonneg (Nat.cast_nonneg (α := ℝ) b)
      (sq_nonneg y))
    rw [Nat.cast_succ,pow_succ x b,pow_succ (x+y) b]
    linarith only [e,a]

variable {k r u R : ℕ}

theorem strict_factor (k : ℕ) (hr : 0 < r) (hu : 0 < u)
    (h : R+1=(r+1)*(u+1)) :
    (k+1:ℝ)^(r+1)*(k+R+1:ℝ) < (k+u+1:ℝ)^(r+1)*(k+r+1:ℝ) := by
  have e : (R:ℝ)+1=((r:ℝ)+1)*((u:ℝ)+1) := by exact_mod_cast h
  have a := elementary (show (0:ℝ) ≤ k+1 by positivity)
    (Nat.cast_nonneg (α := ℝ) u) (r+1)
  rw [Nat.cast_succ,show (k:ℝ)+1+u=k+u+1 by ring] at a
  rw [add_assoc (k:ℝ) (R:ℝ) 1,e]
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ k+1 by positivity)
  have g := mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ k+r+1 by positivity)
  have d : (0:ℝ) < (k+1:ℝ)^(r+1)*((r:ℝ)+1)*u*r := by positivity
  linarith only [g,d]

def beats (k r u R : ℕ) :=
  (k:ℝ)^(r+1)*coef k R < (coef k u)^(r+1)*coef k r

theorem next_beats (hk : 0 < k) (hr : 0 < r) (hu : 0 < u)
    (h : R+1=(r+1)*(u+1))
    (ih : (k:ℝ)^(r+1)*coef k R ≤ (coef k u)^(r+1)*coef k r) :
    beats (k+1) r u R := by
  have e := strict_factor k hr hu h
  have p : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have b : 0 < (k:ℝ)^(r+1)*coef k R :=
    mul_pos (pow_pos p _) (coef_pos _ _ hk)
  have v := mul_lt_mul_of_pos_left e b
  have w := mul_le_mul_of_nonneg_right ih
    (by positivity : 0 ≤ (k+u+1:ℝ)^(r+1)*(k+r+1:ℝ))
  unfold beats
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (k:ℝ)^(r+1)*k)
  calc
    _ = ((k:ℝ)^(r+1)*coef k R)*((k+1:ℝ)^(r+1)*(k+R+1:ℝ)) := by
      rw [mul_mul_mul_comm _ (coef (k+1) R),coef_ratio,Nat.cast_succ]
      ring
    _ < _ := v.trans_le w
    _ = _ := by
      rw [mul_mul_mul_comm _ (coef (k+1) r),← mul_pow,coef_ratio,coef_ratio,mul_pow]
      ring

theorem separation (hk : 2 ≤ k) (hr : 0 < r) (hu : 0 < u)
    (h : R+1=(r+1)*(u+1)) :
    beats k r u R := by
  induction k,hk using Nat.le_induction with
  | base =>
    apply next_beats (by decide : 0 < 1) hr hu h
    simp [coef_one]
  | succ k hk ih =>
    exact next_beats (by omega) hr hu h (le_of_lt ih)

end
end Prophet58.Match

/-! Factor out a common order from the upper bound and choose an
upper comparison probability slightly larger than the leading term
of the matched low probability. -/
namespace Prophet58.Match
noncomputable section
open Real Set Filter Topology

def leadingCost (k u d : ℕ) (w z a b : ℝ) :=
  coef k (d+u)*w^(d+u+1)*a+z*coef k d*w^(d+1)*b

def correction (k u d : ℕ) (w z p : ℝ) :=
  w^d*(1-p)*(coef k u*w^(u+1)-z*(1+((k-1:ℕ):ℝ)*w*p)-
    coef (k-1) (u+1)*w^(u+2)*p^2)

def trial (k r d u : ℕ) (z w t : ℝ) :=
  leadingCost k u d w z
    (t^((r+1)*(u+1)-(d+u+1))) (t^(d+u+1-(r+1)*u)) -
    if d+u+1=(r+1)*(u+1) then correction k u d w z (t^(r+1)) else 0

theorem near {f g : ℝ → ℝ} {t : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : f t < g t) : ∀ᶠ x in 𝓝[>] t, f x < g x :=
  mem_nhdsWithin_of_mem_nhds ((isOpen_lt hf hg).mem_nhds h)

theorem near_pos (t : ℝ) : ∀ᶠ x in 𝓝[>] t, t < x :=
  self_mem_nhdsWithin

theorem from_above {f : ℝ → ℝ} {c a : ℝ} (hf : Continuous f) (h : f c < a) :
    ∃ w, c < w ∧ f w < a :=
  ((near_pos c).and (near hf (show Continuous (fun _ : ℝ => a) from continuous_const) h)).exists

theorem inverse_power {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∃ y : ℝ, 0 < y ∧ y^(n+1)=x := by
  have h : x ≤ (x+1)^(n+1) := by
    have v := pow_le_pow_right₀ (a := x+1) (by linarith only [hx])
      (show 1 ≤ n+1 by omega)
    rw [pow_one] at v
    exact (le_add_of_nonneg_right zero_le_one).trans v
  obtain ⟨y,hy,r⟩ := intermediate_value_Icc (show 0 ≤ x+1 by positivity)
    ((continuous_id'.pow (n+1)).continuousOn)
    (show x ∈ Icc ((0:ℝ)^(n+1)) ((x+1)^(n+1)) by
      rw [zero_pow (by omega : n+1 ≠ 0)];exact ⟨hx.le,h⟩)
  refine ⟨y,lt_of_le_of_ne hy.1 ?_,r⟩
  intro e
  subst y
  change (0:ℝ)^(n+1)=x at r
  rw [zero_pow (by omega : n+1 ≠ 0)] at r
  exact hx.ne r

variable {k r d u : ℕ} {c w z : ℝ}

theorem trial_cont (k r d u : ℕ) (z w : ℝ) :
    Continuous (trial k r d u z w) := by
  unfold trial
  by_cases e : d+u+1=(r+1)*(u+1)
  · simp only [if_pos e,correction,leadingCost]
    fun_prop
  simp only [if_neg e,leadingCost]
  fun_prop

theorem horizontal (k r d u : ℕ) (z t : ℝ) :
    Continuous (fun w => trial k r d u z w t) := by
  unfold trial
  by_cases e : d+u+1=(r+1)*(u+1)
  · simp only [if_pos e,correction,leadingCost]
    fun_prop
  simp only [if_neg e,leadingCost]
  fun_prop

theorem cutoff (hk : 2 ≤ k) (hr : 0 < r) (hu : 0 < u)
    (e : d+u+1=(r+1)*(u+1)) (hc : 0 < c)
    (root : coef k (d+u)*c^(d+u+1)=coef k r) :
    (k:ℝ) < coef k u*c^(u+1) := by
  have v := separation hk hr hu e
  unfold beats at v
  have b : 0 < coef k (d+u) := coef_pos _ _ (by omega)
  have eq : (coef k u*c^(u+1))^(r+1)*coef k (d+u)=
      coef k u^(r+1)*coef k r := by
    rw [mul_pow,← pow_mul,Nat.mul_comm (u+1) (r+1),← e,← root]
    ring
  by_contra! p
  have q := pow_le_pow_left₀ (mul_nonneg (coef_pos k u (by omega)).le
    (pow_nonneg hc.le _)) p (r+1)
  exact not_le.mpr v (eq ▸ mul_le_mul_of_nonneg_right q b.le)

theorem price_at_root (hk : 0 < k) (hr : 0 < r) (hu : 0 < u)
    (lo : (r+1)*u < d+u+1) (hi : d+u+1 ≤ (r+1)*(u+1))
    (cond : d+u+1=(r+1)*(u+1) → 2 ≤ k) (hc : 0 < c)
    (root : coef k (d+u)*c^(d+u+1)=coef k r) :
    ∃ z : ℝ, k < z ∧ trial k r d u z c 0 < coef k r := by
  have bp : (0:ℝ)^(d+u+1-(r+1)*u)=0 := zero_pow (by omega)
  rcases hi.eq_or_lt with e|e
  · obtain ⟨z,hz,sz⟩ := exists_between (cutoff (cond e) hr hu e hc root)
    refine ⟨z,hz,?_⟩
    rw [trial,if_pos e,leadingCost,bp,show (r+1)*(u+1)-(d+u+1)=0 by omega,
      pow_zero,root,correction,zero_pow (by omega : r+1 ≠ 0)]
    have q := mul_pos (pow_pos hc d) (sub_pos.mpr sz)
    linarith only [q]
  refine ⟨(k:ℝ)+1,by linarith,?_⟩
  have hp := coef_pos k r hk
  rw [trial,if_neg e.ne,leadingCost,bp,
    zero_pow (by omega : (r+1)*(u+1)-(d+u+1) ≠ 0)]
  linarith only [hp]

theorem choose_constants (hk : 0 < k) (hr : 0 < r) (hu : 0 < u)
    (lo : (r+1)*u < d+u+1) (hi : d+u+1 ≤ (r+1)*(u+1))
    (cond : d+u+1=(r+1)*(u+1) → 2 ≤ k) :
    ∃ z w : ℝ, k < z ∧ 0 < w ∧ coef k r < coef k (d+u)*w^(d+u+1) ∧
      trial k r d u z w 0 < coef k r := by
  have p := coef_pos k r hk
  have b := coef_pos k (d+u) hk
  obtain ⟨c,hc,wc⟩ := inverse_power (div_pos p b) (d+u)
  rw [eq_div_iff b.ne',mul_comm] at wc
  obtain ⟨z,hz,hg⟩ := price_at_root hk hr hu lo hi cond hc wc
  obtain ⟨w,h,h'⟩ := from_above (horizontal k r d u z 0) hg
  refine ⟨z,w,hz,hc.trans h,?_,h'⟩
  exact wc.symm.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hc.le (by omega)) b)

end
end Prophet58.Match

/-! Matched counts are quantified directly over ordinary probability
laws. A block comparison for the single-slot case uses truncated
height integrals and allows an arbitrary outside option. -/
namespace Prophet58.Match
noncomputable section
open Real MeasureTheory Set Filter IID

def Matches (k n N : ℕ) (L H : Law) :=
  ∀ t : ℝ, 0 ≤ t → Beta.capped (freq L t) n k = Beta.capped (freq H t) N k

def Universal (k n N : ℕ) :=
  ∀ L H : Law, Matches k n N L H → online H N k ≤ online L n k

theorem Matches.equal {k n N : ℕ} {L H : Law} (e : Matches k n N L H) :
    prophet L n k = prophet H N k := by
  unfold prophet
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  exact e t (le_of_lt ht)

theorem online_le (D : Law) (n k : ℕ) : online D n k ≤ prophet D n k := by
  obtain ⟨f,hf,ef⟩ := realized D n k
  rw [← ef,← offline]
  exact integral_mono (hf.integrable D) (top_int D n k) (fun w => (hf.feasible w).prophet_bound)

theorem full_match (k N : ℕ) : Universal k k N := by
  intro L H e
  refine (online_le H N k).trans_eq ?_
  rw [← e.equal,full_prophet _ _ _ le_rfl,online_full _ _ _ le_rfl]

theorem empty (q : ℝ) (n : ℕ) : Beta.capped q n 0 = 0 := by cases n <;> rfl

theorem single (q : ℝ) (n : ℕ) :
    Beta.capped q n 1 = 1-(1-q)^n := by
  induction n with
  | zero => simp [Beta.capped]
  | succ n ih =>
    rw [Beta.capped,empty,ih,pow_succ]
    ring

theorem divide {k m : ℕ} (hk : 0 < k) {L H : Law} (e : Matches 1 k (m*k) L H)
    {t : ℝ} (ht : 0 ≤ t) : Beta.capped (freq H t) m 1=freq L t := by
  have d := e t ht
  rw [single,single,pow_mul] at d
  have a := sub_nonneg.mpr (freq_range L t).2
  have b := pow_nonneg (sub_nonneg.mpr (freq_range H t).2) m
  have p : 1-freq L t=(1-freq H t)^m := by
    rcases lt_trichotomy (1-freq L t) ((1-freq H t)^m) with h|h|h
    · linarith only [d,pow_lt_pow_left₀ h a hk.ne']
    · exact h
    · linarith only [d,pow_lt_pow_left₀ h b hk.ne']
  rw [single,← p]
  ring

def running (L : Law) (m : ℕ) (d t : ℝ) :=
  if t < d then (1:ℝ) else Beta.capped (freq L t) m 1

theorem running_int (L : Law) (m : ℕ) (d : ℝ) : Integrable (running L m d) heights := by
  have e : running L m d = fun t => above d t +
      (Ici d).indicator (fun x => Beta.capped (freq L x) m 1) t := by
    funext t
    by_cases h : t < d
    · simp [running,above,indicator,h,not_le.mpr h]
    simp [running,above,indicator,h,le_of_not_gt h]
  rw [e]
  exact (above_calc d).1.add ((prophet_integrable L _ _).indicator measurableSet_Ici)

theorem running_range (L : Law) (m : ℕ) (d t : ℝ) :
    0 ≤ running L m d t ∧ running L m d t ≤ 1 := by
  rw [running]
  split
  · exact ⟨zero_le_one,le_rfl⟩
  refine ⟨(cap_range (freq_range L t).1 (freq_range L t).2 _ _).1,?_⟩
  rw [single]
  exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr (freq_range L t).2) _)

theorem tail_max (L : Law) (d t : ℝ) :
    tail L (fun x => max x d) t = if t < d then 1 else freq L t := by
  by_cases h : t < d
  · have u : {x : ℝ | t < max x d}=univ := eq_univ_of_forall
      (fun x => h.trans_le (le_max_right x d))
    rw [tail,u,measureReal_univ_eq_one,if_pos h]
  rw [tail,if_neg h,freq,tail]
  congr 1
  ext x
  simp [lt_max_iff,h]

theorem choice (L : Law) {d : ℝ} (hd : 0 ≤ d) :
    (∫ x, max x d ∂L.μ) =
      (∫ t, min (freq L d) (freq L t) ∂heights)+(1-freq L d)*d := by
  have a := (freq_range L d).1
  have b := sub_nonneg.mpr (freq_range L d).2
  have u : Integrable (fun t => min (freq L d) (freq L t)) heights := by
    have h := int_layer L a b
    simpa only [layer,add_sub_cancel,add_sub_cancel_left,
      show freq L d+(1-freq L d)=1 by ring,mul_one] using h
  have m := fun {s t : ℝ} (h : s ≤ t) =>
    (show freq L t ≤ freq L s from measureReal_mono (μ := L.μ)
      (fun _ hw => lt_of_le_of_lt h hw))
  have hi : Integrable (fun x => max x d) L.μ := L.finite.sup (integrable_const _)
  have hn : 0 ≤ᵐ[L.μ] (fun x => max x d) := Eventually.of_forall
    (fun x => hd.trans (le_max_right x d))
  have r := (above_calc d).2
  rw [max_eq_left hd] at r
  rw [← tail_integral hi hn]
  rw [show (1-freq L d)*d = ∫ t, (1-freq L d)*above d t ∂heights by
    rw [integral_const_mul,r],← integral_add u ((above_calc d).1.const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  rw [tail_max]
  by_cases h : t < d
  · simp [h,above,indicator,min_eq_left (m h.le)]
  simp [h,above,indicator,min_eq_right (m (le_of_not_gt h))]

theorem bound_outside {L : Law} {u : ℝ → ℝ} (hi : Integrable u heights)
    (hr : ∀ t : ℝ, 0 ≤ u t ∧ u t ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (he : a ≤ ∫ t, u t ∂heights)
    {v : ℝ → ℝ} (hv : Integrable v heights)
    (eq : ∀ t, v t = freq L t+(1-freq L t)*u t) :
    (∫ x, max x a ∂L.μ) ≤ ∫ t, v t ∂heights := by
  have g := (freq_range L a).1
  have j := sub_nonneg.mpr (freq_range L a).2
  have w := int_layer L g j
  simp only [layer,show freq L a+(1-freq L a)=1 by ring,mul_one] at w
  rw [choice L ha]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he j)).trans ?_
  rw [← integral_const_mul,← integral_add w (hi.const_mul _)]
  apply integral_mono (w.add (hi.const_mul _)) hv
  intro t
  change min (freq L a) (freq L t)+(1-freq L a)*u t ≤ _
  rw [eq]
  rcases le_total (freq L a) (freq L t) with h|h
  · rw [min_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hr t).2)]
  rw [min_eq_right h]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (hr t).1]

theorem value_step (L : Law) (n : ℕ) :
    online L (n+1) 1 = ∫ x, max x (online L n 1) ∂L.μ := by
  have z : online L n 0 = 0 := by cases n <;> rfl
  rw [online,z]
  simp only [add_zero]

theorem block (L : Law) (n m : ℕ) {d : ℝ} (hd : 0 ≤ d) (h : online L n 1 ≤ d) :
    online L (n+m) 1 ≤ ∫ t, running L m d t ∂heights := by
  induction m with
  | zero =>
    have e : running L 0 d = above d := by
      funext t
      by_cases a : t < d <;> simp [running,above,indicator,a,Beta.capped]
    rw [e,(above_calc d).2,max_eq_left hd,Nat.add_zero]
    exact h
  | succ m ih =>
    rw [Nat.add_succ,value_step]
    apply bound_outside (running_int L m d) (running_range L m d)
      (online_nonnegative _ _ _) ih (running_int L (m+1) d)
    intro t
    by_cases e : t < d
    · simp only [running,if_pos e]
      ring
    simp only [running,if_neg e,Beta.capped,empty]
    ring

theorem group {n m : ℕ} (hn : 0 < n) : Universal 1 n (m*n) := by
  intro L H e
  have q (i : ℕ) : online H (m*i) 1 ≤ online L i 1 := by
    induction i with
    | zero => rw [Nat.mul_zero];exact le_rfl
    | succ i ih =>
      have a := online_nonnegative L i 1
      have b := block H (m*i) m a ih
      rw [Nat.mul_succ,value_step]
      refine b.trans_eq ?_
      have c : Integrable (fun x => max x (online L i 1)) L.μ :=
        L.finite.sup (integrable_const _)
      have v : 0 ≤ᵐ[L.μ] (fun x => max x (online L i 1)) :=
        Eventually.of_forall fun x => a.trans (le_max_right _ _)
      rw [← tail_integral c v]
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      rw [running,tail_max]
      split
      · rfl
      · exact divide hn e (a.trans (le_of_not_gt (by assumption)))
  exact q n

end
end Prophet58.Match
