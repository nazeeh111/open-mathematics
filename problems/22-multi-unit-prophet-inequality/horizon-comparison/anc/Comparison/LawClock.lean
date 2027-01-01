import Comparison.InitialData
import Comparison.NoSlack

/-! Apply a time table to each of the original infima. The two seed
laws are arbitrary. The weak test needs no positive slack or lower
bound on the deficit. -/
namespace Prophet58.Encounter.Wait.Integer
open Set MeasureTheory IID Channel
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 7200

variable {g : Grid} {k m j : ℕ} {a : StartData} {B C : ℤ} {X : List Block}
  {μ b c t D : ℝ}

theorem beginning (u : Line k m j 1 μ c b t) :
    Frame m (Support.price k m j 1 μ) b t (fun x => c*t*x/1) (fun x => c*x/1) := by
  let M := (m:ℝ)+2
  have p : 0 < M := by unfold M;positivity
  have h := u.pos
  have r := le_trans (by positivity : 0 ≤ 1/M) u.start
  refine Frame.from_price (L:=1) (W:=fun x => c*t*x) (H:=fun x => c*x)
    u.scale (by decide) (by omega) (by simp) ?_ ?_ ?_ ?_
  · intro x hx
    exact (mul_le_of_le_one_right (mul_nonneg h r) hx.2).trans u.bound
  · exact fun x hx => mul_nonneg h hx.1
  · intro p hp x hx z hz
    exact le_of_eq (by unfold mix;ring)
  intro y hy
  obtain ⟨v,w,f⟩ := Prophet58.Encounter.initial 1 j
    (show 0 < (k:ℝ)+1 by positivity) p u.scale h u.cap u.nonneg u.pay
    (mul_div_cancel₀ 1 p.ne') (by positivity) u.start u.stop hy.2
  exact ⟨v,w,ofBill f⟩

def valid (g : Grid) (a : StartData) (B C : ℤ) (X : List Block) (ls : List Interval) :=
  decide (0 ≤ C) && a.ok g B X && walk g B a.time X ls C

variable {ls : List Interval}

theorem prepare (q : Budget g k m) (e : valid g a B C X ls = true) :
    Line k m g.j 1 (g.μ/g.S) (coeff g a) (money g B C) (a.time/g.T) ∧
    reachable m (tariff g k m) (money g B C) (a.time/g.T)
      (fun x => coeff g a*(a.time/g.T)*x/1) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨p,h⟩,w⟩ := e
  have l := a.line q h p
  have b := beginning l
  have t := walk_sound q l.free w
  refine ⟨l,?_⟩
  intro ε hp
  apply (t ε hp).prepend (b.enlarge (le_add_of_nonneg_right hp.le)) le_rfl
  intro y hy
  simp only [sub_self,zero_mul,div_one]
  rw [a.value q.size h y hy,a.rate q.size h,sub_self]

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem weak (q : Budget g k m) (e : valid g a B C X ls = true)
    (cal : Calibration k m) (bill : money g B C+sumFee (tariff g k m) cal.t ≤ deficit cal.t) :
    seededValue ν' (k+1) (k+m+3) ≤ seededValue ν (k+1) (k+m+2) := by
  obtain ⟨u,v⟩ := prepare q e
  have r := u.opening v
  exact r.weak ν ν' (mul_div_cancel₀ _ (by positivity))
    (show 0 ≤ coeff g a*(1/((m:ℝ)+2))/1 from
      div_nonneg (mul_nonneg u.pos (by positivity)) zero_le_one)
    (fun x _ => by ring) u.free u.first_cost cal bill

theorem original (q : Budget g k m) (e : valid g a B C X ls = true)
    (hk : 4 ≤ k+1) (hm : 4 ≤ m+2) (deg : g.j ≤ m+1)
    (low : 0 ≤ D)
    (paid : money g B C + Support.factor (k+1) (m+2) (g.μ/g.S) g.j *
      ((1 - Moment.estimate (k+1) (m+2) / (k+1))*moment k m g.j) ≤
      Moment.estimate (k+1) (m+2)-D) :
    D / (((m:ℝ)+2)*((k:ℝ)+m+2)) <
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) := by
  obtain ⟨u,v⟩ := prepare q e
  exact u.original ν ν' v hk hm deg low (by simpa only [one_mul,mul_one] using paid)

#print axioms weak
#print axioms original
end
end Prophet58.Encounter.Wait.Integer
