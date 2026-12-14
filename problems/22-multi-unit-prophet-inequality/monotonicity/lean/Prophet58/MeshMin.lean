import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Propagation of a slope bound where the trajectory is nonnegative. -/
namespace Prophet58.Mesh
noncomputable section
open Set Filter Topology

theorem guard {f : ℝ → ℝ} {c b : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hf : ContinuousOn f (Icc 0 b)) (hz : f 0 = 0)
    (hd : ∀ t ∈ Icc (0:ℝ) b, 0 ≤ f t → ∃ d, HasDerivAt f d t ∧ c ≤ d) :
    c*b ≤ f b := by
  by_contra! h
  have h' : f b/b < c := (div_lt_iff₀ hb).mpr h
  obtain ⟨k,hk,hkc⟩ := exists_between (max_lt hc h')
  have p := (max_lt_iff.mp hk).1
  have q := (div_lt_iff₀ hb).mp (max_lt_iff.mp hk).2
  let g (x : ℝ) := f x-k*x
  have cg : ContinuousOn g (Icc 0 b) :=
    hf.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.le) cg
  have h₀ := hm (show (0:ℝ) ∈ Icc 0 b from ⟨le_rfl,hb.le⟩)
  change f 0-k*0 ≤ f x-k*x at h₀
  have xpos := mul_nonneg p.le hx.1
  have hxb : x < b := hx.2.lt_of_ne (by
    intro e
    rw [e,hz,mul_zero] at h₀
    linarith)
  obtain ⟨d,v,l⟩ := hd x hx (by linarith)
  have e : HasDerivAt g (d-k) x := by
    simpa only [g,mul_one] using v.sub ((hasDerivAt_id' x).const_mul k)
  have a := e.tendsto_slope_zero_right.eventually (lt_mem_nhds (sub_pos.mpr (hkc.trans_le l)))
  have b' : ∀ᶠ t in 𝓝[>] (0:ℝ), t < b-x :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hxb))
  obtain ⟨t,ht,hy,hz⟩ := (a.and (b'.and self_mem_nhdsWithin)).exists
  have z : 0 < t := hz
  have u : x+t ∈ Icc 0 b := ⟨by linarith [hx.1],by linarith⟩
  rw [smul_eq_mul] at ht
  exact (not_lt.mpr (hm u)) (sub_pos.mp (pos_of_mul_pos_right ht (by positivity)))

end
end Prophet58.Mesh
