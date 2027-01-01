import Comparison.HalfTime
import Comparison.LineStart
import Comparison.Evidence

/-! The clock may start at any fixed time after the first pass.
The same bound at that time suffices for each larger pass budget.
The last inequality is in the units of the actual prophet model. -/
namespace Prophet58.Encounter.Wait
open Set MeasureTheory IID Channel
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 6400

variable {m k j : ℕ} {s μ C B t r D : ℝ} {W H fee : ℝ → ℝ}

theorem Frame.finish_one (f : Frame m fee B 1 W H)
    (free : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ fee p) :
    reachable m fee B 1 W := by
  have v := f.bound 0 ⟨le_rfl,zero_le_one⟩
  exact ((finish m (f.base.trans v) free).prepend f le_rfl
    (fun y hy => by simp only [sub_self,zero_mul];exact sub_nonneg.mpr (f.bound _ hy))).approx

theorem reachable.back (f : Frame m fee B r W H) (rt : r ≤ t)
    (R : reachable m fee B t (fun y => W y+(t-r)*H y)) :
    reachable m fee B r W := by
  intro ε h
  refine (R ε h).prepend (f.enlarge (le_add_of_nonneg_right h.le)) rt ?_
  intro y _
  simp only [add_sub_cancel_left]
  exact le_rfl

structure Line (k m j : ℕ) (s μ C B t : ℝ) : Prop where
  scale : 0 < s
  start : 1/((m:ℝ)+2) ≤ t
  stop : t ≤ 1
  pos : 0 ≤ C
  cap : C ≤ ((m:ℝ)+2)*s
  bound : C*t ≤ s*B
  nonneg : 0 ≤ μ
  pay : ∀ l : ℝ, 0 ≤ l → l*((k:ℝ)+1)*s ≤ C+μ*l^(j+1)

theorem Line.free (a : Line k m j s μ C B t) :
    ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ Support.price k m j s μ p := by
  intro p hp
  have mp := a.nonneg
  have sp := a.scale
  have dp := sub_pos.mpr hp.2
  have pl := hp.1
  unfold Support.price Support.factor Channel.pay odds
  positivity

theorem Line.initial (a : Line k m j s μ C B t) :
    Frame m (Support.price k m j s μ) B (1/((m:ℝ)+2))
      (fun x => C*(1/((m:ℝ)+2))*x/s) (fun x => C*x/s) := by
  let M := (m:ℝ)+2
  have p : 0 < M := by unfold M;positivity
  have h := a.pos
  have r : 0 ≤ 1/M := by positivity
  refine Frame.from_price (L:=1) (W:=fun x => C*(1/M)*x) (H:=fun x => C*x)
    a.scale (by decide) (by omega) (by simp) ?_ ?_ ?_ ?_
  · intro x hx
    exact (mul_le_of_le_one_right (mul_nonneg h r) hx.2).trans
      ((mul_le_mul_of_nonneg_left a.start h).trans a.bound)
  · exact fun x hx => mul_nonneg h hx.1
  · intro u hu x hx z hz
    exact le_of_eq (by unfold mix;ring)
  intro y hy
  obtain ⟨u,v,f⟩ := Prophet58.Encounter.initial 1 j
    (show 0 < (k:ℝ)+1 by positivity) p a.scale h a.cap a.nonneg a.pay
    (mul_div_cancel₀ 1 p.ne') r le_rfl (a.start.trans a.stop) hy.2
  exact ⟨u,v,ofBill f⟩

theorem Line.opening (a : Line k m j s μ C B t)
    (R : reachable m (Support.price k m j s μ) B t (fun x => C*t*x/s)) :
    reachable m (Support.price k m j s μ) B (1/((m:ℝ)+2))
      (fun x => C*(1/((m:ℝ)+2))*x/s) := by
  apply reachable.back a.initial a.start
  convert R using 1
  funext x
  ring

theorem Line.first_cost (a : Line k m j s μ C B t) :
    ∀ p ∈ Ioo (0:ℝ) 1,
      p ≤ (1-p)*(C*(1/((m:ℝ)+2))/s)+Support.price k m j s μ p := by
  intro p hp
  let K := (k:ℝ)+1
  let M := (m:ℝ)+2
  have kp : 0 < K := by unfold K;positivity
  have mp : 0 < M := by unfold M;positivity
  have d := sub_pos.mpr hp.2
  have u : 0 ≤ M/K*odds p :=
    mul_nonneg (div_nonneg mp.le kp.le) (div_nonneg hp.1.le d.le)
  obtain ⟨h,e⟩ := pay_charge kp mp hp μ j
  have w := mul_le_mul_of_nonneg_left (a.pay _ u) d.le
  change (1-p)*(M/K*odds p*K*s) ≤ _ at w
  rw [← mul_assoc (1-p),h,mul_add (1-p),e] at w
  have sp := a.scale
  unfold Support.price
  change p ≤ (1-p)*(C*(1/M)/s) + Support.factor K M μ j*Channel.pay j p/s
  rw [← mul_div_assoc,← add_div,le_div_iff₀ sp]
  apply le_of_mul_le_mul_left _ mp
  have q : M*((1-p)*(C*(1/M)))=(1-p)*C := by field_simp
  rw [mul_add,q]
  linarith only [w]

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem Line.compare (a : Line k m j s μ C B t)
    (R : reachable m (Support.price k m j s μ) B t (fun x => C*t*x/s))
    (cal : Calibration k m) (low : 0 ≤ D)
    (cash : B+sumFee (Support.price k m j s μ) cal.t < deficit cal.t-D) :
    D / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  let ε := (deficit cal.t-D-(B+sumFee (Support.price k m j s μ) cal.t))/2
  have e : 0 < ε := half_pos (sub_pos.mpr cash)
  have r := a.opening R ε e
  have v := r.comparison ν ν' (mul_div_cancel₀ _ (by positivity))
    (show 0 ≤ C*(1/((m:ℝ)+2))/s from div_nonneg (mul_nonneg a.pos (by positivity)) a.scale.le)
    (fun x _ => by ring) a.free a.first_cost cal (saving:=D+ε)
    (by unfold ε;linarith only [cash]) (add_nonneg low e.le)
  exact lt_of_lt_of_le (div_lt_div_of_pos_right (lt_add_of_pos_right D e) (by positivity)) v

theorem Line.original (a : Line k m j s μ C B t)
    (R : reachable m (Support.price k m j s μ) B t (fun x => C*t*x/s))
    (hk : 4 ≤ k+1) (hm : 4 ≤ m+2) (deg : j ≤ m+1) (low : 0 ≤ D)
    (paid : B*s + Support.factor (k+1) (m+2) μ j *
      ((1 - Moment.estimate (k+1) (m+2) / (k+1))*moment k m j) ≤
      s*(Moment.estimate (k+1) (m+2)-D)) :
    D / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  obtain ⟨cal⟩ := calibration k m
  apply a.compare ν ν' R cal low
  rw [Support.total_price,← lt_sub_iff_add_lt',div_lt_iff₀ a.scale]
  have free := a.nonneg
  have f : 0 ≤ Support.factor (k+1) (m+2) μ j := by unfold Support.factor;positivity
  have bound := (pay_bound cal deg).trans
    (mul_le_mul_of_nonneg_right (Support.val_cap cal hk hm) (moment_positive k m j).le)
  have l := mul_le_mul_of_nonneg_left bound f
  have r := mul_lt_mul_of_pos_left (Moment.verified_bound hk hm cal) a.scale
  linarith only [l,r,paid]

#print axioms Line.original
end
end Prophet58.Encounter.Wait
