import Comparison.AllLater

/-! A linear initial interval, with no dependence on a lower positive
bound for the time. It includes the first pass of every horizon. -/
namespace Prophet58.Encounter
open Set
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400

variable {L j : ℕ} {M K s C μ t δ y : ℝ}

theorem initial (L : ℕ) (j : ℕ) (kp : 0 < K) (mp : 0 < M)
    (sp : 0 < s) (cp : 0 ≤ C) (cap : C ≤ M*s) (free : 0 ≤ μ)
    (charge : ∀ r : ℝ, 0 ≤ r → r*K*s ≤ C + μ*r^(j+1))
    (dt : M*δ=1) (dp : 0 ≤ δ) (tm : δ ≤ t) (tu : t ≤ 1) (yu : y ≤ 1) :
    ∃ u v, Bill L j t δ K M s μ u v y (fun a => C*t*a) (fun a => C*a) := by
  let u := min (s+C*t) (M*t*s)
  let v := C*(t-δ)
  have tl := dp.trans tm
  have ul : 0 ≤ u := le_min (by positivity) (by positivity)
  have mx : δ*u ≤ s*t := by
    have a := mul_le_mul_of_nonneg_left (min_le_right (s+C*t) (M*t*s)) dp
    change δ*u ≤ δ*(M*t*s) at a
    linarith only [a,congrArg (fun z => z*(t*s)) dt]
  have sep : s+v ≤ u := by
    dsimp only [u,v]
    apply le_min
    · linarith only [mul_nonneg cp dp]
    linarith only [mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr tm),
      congrArg (fun z => z*s) dt]
  refine ⟨u,v,⟨?_,?_⟩,?_⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos sp.le
      (sub_nonpos.mpr tu)).trans (mul_nonneg dp ul)
  · intro x hx
    have q : 0 ≤ kernel L x := pow_nonneg (le_max_left _ _) _
    linarith only [sep,mul_nonneg sp.le q,mul_le_mul_of_nonneg_right mx hx]
  intro x hx z hz r hr
  have e : u-C*t ≤ s := by dsimp only [u];linarith only [min_le_left (s+C*t) (M*t*s)]
  have w : r*K*(C*t*x-C*t*y+u*(y-x)) ≤ r*K*s*y := by
    have p := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr hx.2)
    rw [mul_assoc (r*K) s]
    exact mul_le_mul_of_nonneg_left (by linarith only [p,mul_nonneg sp.le hx.1])
      (mul_nonneg hr kp.le)
  have a := mul_le_mul_of_nonneg_right (charge r hr) (hx.1.trans hx.2)
  have b := mul_le_mul_of_nonneg_left yu (mul_nonneg free (pow_nonneg hr (j+1)))
  have g : M*(C*t*z-C*t*y+v*(y-z))=C*(z-y) := by
    unfold v
    linarith only [congrArg (fun a => a*C*(z-y)) dt]
  rw [g]
  linarith only [a,w,b]

theorem Bill.shift {u v d : ℝ} {W H : ℝ → ℝ}
    (a : Bill L j t δ K M s μ u v y W H) :
    Bill L j t δ K M s μ u v y (fun x => W x + d) H := by
  refine ⟨a.trial,?_⟩
  intro x hx z hz r hr
  linarith only [a.price x hx z hz r hr]

#print axioms initial
#print axioms Bill.shift
end
end Prophet58.Encounter
