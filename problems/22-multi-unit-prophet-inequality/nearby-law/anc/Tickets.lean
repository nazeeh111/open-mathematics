import Prophet58.BandBound
import Prophet58.Seed

/-! One law at every horizon and a separate certificate for the four-draw
    infimum. The frequency and integral calculations follow the four-point
    method of Four.Upper in the earlier four-five supplement. -/
namespace Prophet58.Tickets
noncomputable section
open MeasureTheory Set Threshold IID
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

section Base
open Band

private def data : List Tile := [
  ⟨0, 2285089351991718, 5582559100886860, 0, 4605218558861249, 0⟩,
  ⟨2285089351991718, 3881450692012181, 4605218558861249, 0, 3338398259033246, 0⟩,
  ⟨3881450692012181, 5743389769438879, 10000000000000000, 5582559100886860, 8614058370803578, 0⟩,
  ⟨5743389769438879, 6763619008737198, 8614058370803578, 4605218558861249, 6676796518066492, 0⟩]

theorem four : 90688/100000 < ratioInf 2 4 ∧ ratioInf 2 4 < 90689/100000 := by
  let p : ℕ := 6763619008737198
  let d : ℕ := 3338398259033246
  let x : ℕ := 5582559100886860
  let r : ℕ := 11026810937753179
  have table : Band.calibrated 1 p d x r data := by
    unfold Band.calibrated Flow
    dsimp only [p,d,x,r]
    decide +kernel
  have hs : chain 0 (data ++ [ending p d]) = true := by
    dsimp only [p,d]
    decide +kernel
  obtain ⟨A⟩ := maximizer 1 1
  have l := Band.upper A hs table
  have h := Band.lower A hs table (by rfl)
  have z : total data = 0 := by rfl
  rw [z] at h
  norm_num [real,r,base,allowance,toll,epsilon] at l h
  rw [original (by decide : 2 ≤ 4)]
  change 90688/100000 < val (1+1) (1+1+2) ∧ val (1+1) (1+1+2) < 90689/100000
  rw [A.sharp,← one_div,lt_div_iff₀ A.fee_pos,div_lt_iff₀ A.fee_pos]
  constructor <;> linarith only [l,h]

end Base

def prize (i : ℕ) : ℝ :=
  if i = 0 then 16 else if i < 3 then 4 else if i < 7 then 3 else 0

theorem expectation (f : ℝ → ℝ) :
    (∫ x, f x ∂initial prize 12 12) = (5*f 0+4*f 3+2*f 4+f 16)/12 := by
  rw [initial_eval]
  norm_num [Finset.sum_range_succ,prize]
  ring1

def law : Law where
  μ := initial prize 12 12
  prob := ⟨by rw [initial_mass]; norm_num⟩
  nn := initial_nn _ _ _ (by intro i; unfold prize; split_ifs <;> norm_num)
  finite := initial_int _ _ _ _
  positive := by rw [expectation]; norm_num

theorem update (n k : ℕ) :
    online law (n+1) (k+1) =
    let A := online law n k
    let B := online law n (k+1)
    (5*max A B+4*max (3+A) B+2*max (4+A) B+max (16+A) B)/12 := by
  rw [online]
  simpa only [zero_add] using expectation
    (fun x => max (x+online law n k) (online law n (k+1)))

theorem probability (t : ℝ) :
    freq law t = (5*(if t < 0 then 1 else 0)+4*(if t < 3 then 1 else 0)+
      2*(if t < 4 then 1 else 0)+(if t < 16 then 1 else 0))/12 := by
  change (initial prize 12 12).real (Ioi t) = _
  rw [← integral_indicator_one measurableSet_Ioi,expectation]
  simp only [indicator,Pi.one_apply,mem_Ioi]

def below (a t : ℝ) : ℝ := if t < a then 1 else 0

theorem width (a : ℝ) (ha : 0 ≤ a) :
    Integrable (below a) heights ∧ (∫ t, below a t ∂heights) = a := by
  have eq : below a = tail law (fun _ => a) := by
    funext t
    by_cases h : t < a <;> simp [below,tail,h]
  have v : (0 : ℝ → ℝ) ≤ᵐ[law.μ] (fun _ => a) :=
    Filter.Eventually.of_forall (fun _ => ha)
  have h : Integrable (fun _ : ℝ => a) law.μ := integrable_const _
  rw [eq,tail_integral h v,integral_const,measureReal_univ_eq_one,one_smul]
  exact ⟨tail_integrable h v,rfl⟩

theorem hindsight (n : ℕ) : prophet law n 2 =
    3*Beta.capped (7/12) n 2 + Beta.capped (3/12) n 2 + 12*Beta.capped (1/12) n 2 := by
  obtain ⟨a,ha⟩ := width 3 (by norm_num)
  obtain ⟨b,hb⟩ := width 4 (by norm_num)
  obtain ⟨c,hc⟩ := width 16 (by norm_num)
  let A := Beta.capped (7/12) n 2 - Beta.capped (3/12) n 2
  let B := Beta.capped (3/12) n 2 - Beta.capped (1/12) n 2
  let C := Beta.capped (1/12) n 2
  have e : (fun t => Beta.capped (freq law t) n 2) =ᵐ[heights]
      (fun t => A*below 3 t+B*below 4 t+C*below 16 t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    change 0 < t at ht
    have zero := not_lt.mpr ht.le
    rw [probability]
    by_cases v : t < 3
    · have w : t < 4 := by linarith
      have z : t < 16 := by linarith
      norm_num [zero,v,w,z,below,A,B,C]
    by_cases w : t < 4
    · have z : t < 16 := by linarith
      norm_num [zero,v,w,z,below,A,B,C]
    by_cases z : t < 16
    · norm_num [zero,v,w,z,below,A,B,C]
    have q : Beta.capped 0 n 2 = 0 :=
      le_antisymm (by simpa using (cap_range le_rfl zero_le_one n 2).2)
        (cap_range le_rfl zero_le_one n 2).1
    norm_num [zero,v,w,z,below,q]
  have ab : Integrable (fun t => A*below 3 t+B*below 4 t) heights :=
    (a.const_mul A).add (b.const_mul B)
  rw [prophet,integral_congr_ae e,integral_add ab (c.const_mul C),
      integral_add (a.const_mul A) (b.const_mul B),integral_const_mul,
      integral_const_mul,integral_const_mul,ha,hb,hc]
  unfold A B C
  ring1

def pay (d u v : ℕ) : ℕ :=
  5*max u v+4*max (3*d+u) v+2*max (4*d+u) v+max (16*d+u) v

def best : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let r := best n
    (pay (12^n) 0 r.1, pay (12^n) r.1 r.2)

theorem scaled_step {n k u v : ℕ}
    (a : (12:ℝ)^n * online law n k = u)
    (b : (12:ℝ)^n * online law n (k+1) = v) :
    (12:ℝ)^(n+1)*online law (n+1) (k+1) = pay (12^n) u v := by
  rw [update]
  dsimp only
  unfold pay
  push_cast
  rw [← a,← b]
  let d := (12:ℝ)^n
  let x := online law n k
  let y := online law n (k+1)
  have z (t : ℝ) : max (t*d+d*x) (d*y) = d*max (t+x) y := by
    rw [mul_max_of_nonneg _ _ (by dsimp [d]; positivity),mul_add,mul_comm t]
  have zz : max (d*x) (d*y) = d*max x y :=
    (mul_max_of_nonneg _ _ (by dsimp [d]; positivity)).symm
  rw [zz,z 3,z 4,z 16,pow_succ]
  dsimp only [d,x,y]
  ring1

theorem best_eq (n : ℕ) :
    (12:ℝ)^n * online law n 1 = (best n).1 ∧
    (12:ℝ)^n * online law n 2 = (best n).2 := by
  induction n with
  | zero => norm_num [best,online]
  | succ n ih =>
    have z : (12:ℝ)^n * online law n 0 = ((0:ℕ):ℝ) := by
      cases n <;> simp [online]
    exact ⟨scaled_step z ih.1,scaled_step ih.1 ih.2⟩

def hits (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let x := hits r n
    (r*12^n+(12-r)*x.1, r*(12^n+x.1)+(12-r)*x.2)

theorem hits_eq (r n : ℕ) (hr : r ≤ 12) :
    (12:ℝ)^n*Beta.capped (r/12) n 1 = (hits r n).1 ∧
    (12:ℝ)^n*Beta.capped (r/12) n 2 = (hits r n).2 := by
  induction n with
  | zero => norm_num [hits,Beta.capped]
  | succ n ih =>
    have z : Beta.capped (r/12) n 0 = 0 := by cases n <;> rfl
    simp only [hits,pow_succ,Beta.capped,z,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_sub hr,Nat.cast_ofNat,← ih.1,← ih.2]
    constructor <;> ring1

def top (n : ℕ) : ℕ := 3*(hits 7 n).2+(hits 3 n).2+12*(hits 1 n).2

theorem top_eq (n : ℕ) : (12:ℝ)^n*prophet law n 2 = top n := by
  rw [hindsight]
  unfold top
  push_cast
  rw [← (hits_eq 7 n (by decide)).2,← (hits_eq 3 n (by decide)).2,← (hits_eq 1 n (by decide)).2]
  simp only [Nat.cast_ofNat,Nat.cast_one]
  ring1

def tests (m : ℕ) : Bool :=
  let n := m+2
  let a := (best n).2
  let b := top n
  (if 5 ≤ n ∧ n ≤ 9 then decide (1000*a < 904*b) else decide (907*b < 1000*a)) &&
  (if n = 7 then decide (10000*a < 8963*b) else decide (8963*b < 10000*a))

set_option maxHeartbeats 8000000 in
theorem table : (List.range 39).all tests = true ∧
    907*32*12^40 < 1000*(best 40).2 := by decide +kernel


/-- The ratio is defined by the original product experiment. -/
def score (n : ℕ) :=
  sSup (decisionRewards law n 2) /
    (∫ w, sSup (topKSums w 2) ∂draws law n)

theorem score_eq {n : ℕ} (hn : 2 ≤ n) :
    score n = online law n 2 / prophet law n 2 := by
  rw [score,(decision_optimal law n 2).csSup_eq,original_prophet law hn]

theorem positive {n : ℕ} (hn : 2 ≤ n) : 0 < prophet law n 2 := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  exact law.positive.trans_le (prophet_min law j 1)

theorem at_most {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (n k : ℕ) :
    Beta.capped q n k ≤ k := by
  induction n generalizing k with
  | zero => simp [Beta.capped]
  | succ n ih =>
    cases k with
    | zero => simp [Beta.capped]
    | succ k =>
      rw [Beta.capped,Nat.cast_succ]
      have z := ih (k+1)
      rw [Nat.cast_succ] at z
      linarith only [mul_le_mul_of_nonneg_left (ih k) hq,
        mul_le_mul_of_nonneg_left z (sub_nonneg.mpr hu)]

theorem top_bound (n : ℕ) : prophet law n 2 ≤ 32 := by
  rw [hindsight]
  have e (q : ℝ) (hl : 0 ≤ q) (hu : q ≤ 1) : Beta.capped q n 2 ≤ 2 := by
    simpa using at_most hl hu n 2
  linarith only [e (7/12) (by norm_num) (by norm_num),
    e (3/12) (by norm_num) (by norm_num),e (1/12) (by norm_num) (by norm_num)]

theorem best_mono : Monotone (fun n => online law n 2) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [update n 1]
  dsimp only
  let A := online law n 1
  let B := online law n 2
  linarith only [le_max_right A B,le_max_right (3+A) B,le_max_right (4+A) B,
    le_max_right (16+A) B]

theorem late {n : ℕ} (hn : 40 ≤ n) : 907/1000 < score n := by
  have test : 907*32*(12:ℝ)^40 < 1000*(best 40).2 := by exact_mod_cast table.2
  rw [← (best_eq 40).2] at test
  have u : 907*32 < 1000*online law 40 2 := by
    apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 12^40)
    linarith only [test]
  have two : 2 ≤ n := by omega
  rw [score_eq two,lt_div_iff₀ (positive two)]
  linarith only [u,best_mono hn,top_bound n]

theorem upper_rule {n a b : ℕ} (hn : 2 ≤ n) (hb : 0 < b)
    (p : b*(best n).2 < a*top n) : score n < (a:ℝ)/b := by
  have t : (b:ℝ)*(best n).2 < (a:ℝ)*top n := by exact_mod_cast p
  rw [← (best_eq n).2,← top_eq n] at t
  rw [score_eq hn,div_lt_div_iff₀ (positive hn) (Nat.cast_pos.mpr hb)]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 12^n)
  linarith only [t]

theorem lower_rule {n a b : ℕ} (hn : 2 ≤ n) (hb : 0 < b)
    (p : a*top n < b*(best n).2) : (a:ℝ)/b < score n := by
  have t : (a:ℝ)*top n < (b:ℝ)*(best n).2 := by exact_mod_cast p
  rw [← (best_eq n).2,← top_eq n] at t
  rw [score_eq hn,div_lt_div_iff₀ (Nat.cast_pos.mpr hb) (positive hn)]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 12^n)
  linarith only [t]

theorem segments {n : ℕ} (hn : 2 ≤ n) :
    ((5 ≤ n ∧ n ≤ 9) → score n < 904/1000) ∧
    (¬(5 ≤ n ∧ n ≤ 9) → 907/1000 < score n) ∧
    (n = 7 → score n < 8963/10000) ∧ (n ≠ 7 → 8963/10000 < score n) := by
  by_cases hi : 40 ≤ n
  · exact ⟨fun v => by omega, fun _ => late hi, fun v => by omega,
      fun _ => lt_trans (by norm_num) (late hi)⟩
  have q := List.all_eq_true.mp table.1 (n-2) (List.mem_range.mpr (by omega))
  simp only [tests,Nat.sub_add_cancel hn,Bool.and_eq_true] at q
  obtain ⟨h,j⟩ := q
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [if_pos x] at h
    simpa using upper_rule (a:=904) (b:=1000) hn (by decide) (of_decide_eq_true h)
  · rw [if_neg x] at h
    simpa using lower_rule (a:=907) (b:=1000) hn (by decide) (of_decide_eq_true h)
  · rw [if_pos x] at j
    simpa using upper_rule (a:=8963) (b:=10000) hn (by decide) (of_decide_eq_true j)
  · rw [if_neg x] at j
    simpa using lower_rule (a:=8963) (b:=10000) hn (by decide) (of_decide_eq_true j)

theorem window {n : ℕ} (hn : 2 ≤ n) :
    (score n < ratioInf 2 4 ↔ 5 ≤ n ∧ n ≤ 9) ∧
    (¬(5 ≤ n ∧ n ≤ 9) → ratioInf 2 4 < score n) ∧
    (n ≠ 7 → score 7 < score n) := by
  obtain ⟨h,g,_,m⟩ := segments hn
  have u (x : ¬(5 ≤ n ∧ n ≤ 9)) : ratioInf 2 4 < score n :=
    four.2.trans (lt_trans (by norm_num) (g x))
  refine ⟨⟨fun v => Classical.byContradiction fun x => (not_lt.mpr (u x).le) v,fun v => ?_⟩,u,fun x => ?_⟩
  · exact (h v).trans (lt_trans (by norm_num) four.1)
  exact ((segments (by decide : 2 ≤ 7)).2.2.1 rfl).trans (m x)

theorem uniform {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 9) :
    ratioInf 2 n ≤ score n ∧ score n < 904/1000 ∧ 90688/100000 < ratioInf 2 4 := by
  have hn : 2 ≤ n := by omega
  refine ⟨?_,(segments hn).1 ⟨lo,hi⟩,four.1⟩
  rw [score_eq hn,original hn]
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  exact val_upper law m 1

theorem direct {n : ℕ} (hn : 2 ≤ n) :
    (sSup (decisionRewards law n 2) / (∫ u, sSup (topKSums u 2) ∂draws law n) <
       sInf (range fun F : Law =>
          sSup (decisionRewards F 4 2) / (∫ u, sSup (topKSums u 2) ∂draws F 4))) ↔
       5 ≤ n ∧ n ≤ 9 := by
  simp only [rewards_eq]
  simpa only [score,ratioInf,rewards_eq] using (window hn).1

theorem independent {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {n : ℕ} (hn : 2 ≤ n) :
    (sSup (seededRewards ν law n 2) / (∫ u, sSup (topKSums u 2) ∂draws law n) <
       seededValue ν' 2 4) ↔ 5 ≤ n ∧ n ≤ 9 := by
  rw [(seeded_optimal ν law n 2).csSup_eq,original_prophet law hn,seeded_original]
  simpa only [score_eq hn] using (window hn).1

/-- A single law witnesses all five strict infimum comparisons. -/
theorem simultaneous :
    ∃ L : Law, ∀ n : ℕ, 5 ≤ n → n ≤ 9 →
      ratioInf 2 n ≤ sSup (decisionRewards L n 2) /
        (∫ w, sSup (topKSums w 2) ∂draws L n) ∧
      sSup (decisionRewards L n 2) /
        (∫ w, sSup (topKSums w 2) ∂draws L n) + 36/12500 < ratioInf 2 4 := by
  refine ⟨law,?_⟩
  intro n l h
  obtain ⟨a,b,c⟩ := uniform l h
  exact ⟨a,show score n + 36/12500 < ratioInf 2 4 by linarith only [b,c]⟩

/-- The original and independently seeded values can use unrelated spaces. -/
theorem different_seeds {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {n : ℕ} (l : 5 ≤ n) (h : n ≤ 9) :
    seededValue ν 2 n + 36/12500 < seededValue ν' 2 4 := by
  rw [seeded_original,seeded_original]
  obtain ⟨a,b,c⟩ := uniform l h
  linarith only [a,b,c]

/-- Quantify the least outside score. The finite test is strict, and
    from forty on the lower bound is uniform. -/
theorem outside_min :
    907/1000 < sInf (score '' {n : ℕ | 2 ≤ n ∧ ¬(5 ≤ n ∧ n ≤ 9)}) := by
  let s := (Finset.Icc 2 40).filter (fun n : ℕ => ¬(5 ≤ n ∧ n ≤ 9))
  have ne : s.Nonempty := ⟨2,by simp [s]⟩
  obtain ⟨j,hj,le⟩ := Finset.exists_min_image s score ne
  have e := Finset.mem_filter.mp hj
  have p := (segments (Finset.mem_Icc.mp e.1).1).2.1 e.2
  have t : 907/1000 < online law 40 2 / 32 := by
    have z : 907*32*(12:ℝ)^40 < 1000*(best 40).2 := by exact_mod_cast table.2
    rw [← (best_eq 40).2] at z
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 12^40)
    linarith only [z]
  refine lt_of_lt_of_le (lt_min p t) (le_csInf ?_ ?_)
  · exact ⟨score 2,2,⟨le_rfl,by omega⟩,rfl⟩
  rintro x ⟨n,⟨hn,he⟩,rfl⟩
  by_cases r : n ≤ 40
  · exact (min_le_left _ _).trans (le n (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn,r⟩,he⟩))
  rw [score_eq hn]
  apply (min_le_right _ _).trans
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 32) (positive hn)]
  exact (mul_le_mul_of_nonneg_left (top_bound n) (online_nonnegative law 40 2)).trans
    (mul_le_mul_of_nonneg_right (best_mono (show 40 ≤ n by omega)) (by norm_num))

end
end Prophet58.Tickets

#print axioms Prophet58.Tickets.four
#print axioms Prophet58.Tickets.hindsight
#print axioms Prophet58.Tickets.best_eq
#print axioms Prophet58.Tickets.top_eq
#print axioms Prophet58.Tickets.table
#print axioms Prophet58.Tickets.expectation
#print axioms Prophet58.Tickets.update
#print axioms Prophet58.Tickets.probability
#print axioms Prophet58.Tickets.width
#print axioms Prophet58.Tickets.scaled_step
#print axioms Prophet58.Tickets.hits_eq
#print axioms Prophet58.Tickets.score_eq
#print axioms Prophet58.Tickets.positive
#print axioms Prophet58.Tickets.at_most
#print axioms Prophet58.Tickets.top_bound
#print axioms Prophet58.Tickets.best_mono
#print axioms Prophet58.Tickets.late
#print axioms Prophet58.Tickets.upper_rule
#print axioms Prophet58.Tickets.lower_rule
#print axioms Prophet58.Tickets.segments
#print axioms Prophet58.Tickets.window
#print axioms Prophet58.Tickets.uniform
#print axioms Prophet58.Tickets.direct
#print axioms Prophet58.Tickets.independent
#print axioms Prophet58.Tickets.simultaneous
#print axioms Prophet58.Tickets.different_seeds
#print axioms Prophet58.Tickets.outside_min
