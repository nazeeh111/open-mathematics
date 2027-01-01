import Comparison.FirstFrame

/-! Use part of the first pass to pay for a take. Keeping this
term replaces the old initial bound λKs by λK(s-C/M). -/
namespace Prophet58.Encounter.Wait
open Set MeasureTheory IID Channel
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 6400

variable {k m j : ℕ} {s μ C K M B δ y t : ℝ}

theorem first_contact (kp : 0 < K)
    (sp : 0 < s) (cap : C ≤ M*s) (free : 0 ≤ μ)
    (charge : ∀ r : ℝ, 0 ≤ r → r*K*(s-δ*C) ≤ C+μ*r^(j+1))
    (dt : M*δ=1) (dp : 0 ≤ δ) (tm : δ ≤ t) (yu : y ≤ 1) :
    ∃ u v, Contact 1 j t δ K M s μ u v y (fun a => C*t*a) (fun a => C*a) := by
  let v := C*(t-δ)
  let u := s+v
  have mx : δ*u ≤ s*t := by
    have a := mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr tm)
    have e : u ≤ M*(s*t) := by
      unfold u v
      linarith only [a,congrArg (fun z => z*s) dt]
    linarith only [mul_le_mul_of_nonneg_left e dp,congrArg (fun z => z*(s*t)) dt]
  have tn : 0 ≤ s-δ*C := by
    have a := mul_le_mul_of_nonneg_left cap dp
    linarith only [a,congrArg (fun z => z*s) dt]
  refine ⟨u,v,?_,?_⟩
  · intro x hx
    have q : 0 ≤ kernel 1 x := pow_nonneg (le_max_left _ _) _
    have h := mul_le_mul_of_nonneg_right mx hx
    unfold u at h ⊢
    linarith only [h,mul_nonneg sp.le q]
  intro x hx z hz r hr
  have w : r*K*(C*t*x-C*t*y+u*(y-x)) ≤ r*K*(s-δ*C)*y := by
    rw [mul_assoc (r*K) (s-δ*C)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hr kp.le)
    unfold u v
    linarith only [mul_nonneg tn hx.1]
  have a := mul_le_mul_of_nonneg_right (charge r hr) (hx.1.trans hx.2)
  have b := mul_le_mul_of_nonneg_left yu (mul_nonneg free (pow_nonneg hr (j+1)))
  have g : M*(C*t*z-C*t*y+v*(y-z))=C*(z-y) := by
    unfold v
    linarith only [congrArg (fun a => a*C*(z-y)) dt]
  rw [g]
  linarith only [a,w,b]

structure Opening (k m j : ℕ) (s μ C B t : ℝ) : Prop where
  scale : 0 < s
  start : 1/((m:ℝ)+2) ≤ t
  pos : 0 ≤ C
  cap : C ≤ ((m:ℝ)+2)*s
  bound : C*t ≤ s*B
  nonneg : 0 ≤ μ
  pay : ∀ l : ℝ, 0 ≤ l → l*((k:ℝ)+1)*(s-1/((m:ℝ)+2)*C) ≤ C+μ*l^(j+1)

theorem Opening.first (a : Opening k m j s μ C B t) :
    Frame m (Support.price k m j s μ) B (1/((m:ℝ)+2))
      (fun x => C*(1/((m:ℝ)+2))*x/s) (fun x => C*x/s) := by
  let M := (m:ℝ)+2
  have p : 0 < M := by unfold M;positivity
  have h := a.pos
  refine Frame.from_price (L:=1) (W:=fun x => C*(1/M)*x) (H:=fun x => C*x)
    a.scale (by decide) (by omega) (by simp) ?_ ?_ ?_ ?_
  · intro i hi
    exact (mul_le_of_le_one_right (by positivity) hi.2).trans
      ((mul_le_mul_of_nonneg_left a.start h).trans a.bound)
  · exact fun x hx => mul_nonneg h hx.1
  · intro p hp x hx z hz
    exact le_of_eq (by unfold mix;ring)
  intro y hy
  exact first_contact (by positivity) a.scale a.cap a.nonneg a.pay
    (mul_div_cancel₀ 1 p.ne') (by positivity) le_rfl hy.2

theorem Opening.available (a : Opening k m j s μ C B t)
    (R : reachable m (Support.price k m j s μ) B t (fun x => C*t*x/s))
    {ε : ℝ} (e : 0 < ε) :
    ∃ U, Rising m (Support.price k m j s μ) U ∧
       ∀ x ∈ Icc (0:ℝ) 1, U (m+2) x ≤ B+ε := by
  have mp : 0 < (m:ℝ)+2 := by positivity
  have rise : reachable m (Support.price k m j s μ) B (1/((m:ℝ)+2))
      (fun x => C*(1/((m:ℝ)+2))*x/s) := by
    apply reachable.back a.first a.start
    convert R using 1
    funext x
    ring
  apply (rise ε e).with_front (mul_div_cancel₀ 1 mp.ne') _
    (a.first.enlarge (le_add_of_nonneg_right e.le))
  · intro z _
    have sp := a.scale
    exact le_of_eq (by field_simp;ring)
  intro p hp
  have up := a.nonneg
  have sp := a.scale
  have v := sub_pos.mpr hp.2
  have u := hp.1
  unfold Support.price Support.factor Channel.pay odds
  positivity

#print axioms Opening.available
end
end Prophet58.Encounter.Wait
