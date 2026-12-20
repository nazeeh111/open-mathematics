import Prophet58.AffineSpan
import Prophet58.ChannelAff13
import Prophet58.ChannelAff14
import Prophet58.ReachAff15
import Prophet58.ReachAff16
import Prophet58.ReachAff17
import Prophet58.ReachAff18
import Prophet58.ReachAff19

/-! Use seven affine grids at the small end of the rejection range. -/
namespace Prophet58.Affine.Grid
noncomputable section

theorem wide_span (M : ℕ) (lo : 13 ≤ M) (hi : M ≤ 19) : Span M (44*M) 0 := by
  interval_cases M
  · exact span _ _ _ (q:=1000000) (c:=509616983053)
      ⟨tail13,rfl,rfl,tail13_ok,tail13_root.le⟩ (by decide +kernel)
  · exact span _ _ _ (q:=1000000) (c:=530704103884)
      ⟨tail14,rfl,rfl,tail14_ok,tail14_root.le⟩ (by decide +kernel)
  · exact span _ _ _ (q:=1000000) (c:=550945795161)
      ⟨tail15,rfl,rfl,tail15_ok,tail15_root.le⟩ (by decide +kernel)
  · exact span _ _ _ (q:=1000000) (c:=570442504295)
      ⟨tail16,rfl,rfl,tail16_ok,tail16_root.le⟩ (by decide +kernel)
  · exact span _ _ _ (q:=1000000) (c:=589348808409)
      ⟨tail17,rfl,rfl,tail17_ok,tail17_root.le⟩ (by decide +kernel)
  · exact span _ _ _ (q:=1000000) (c:=607609481282)
      ⟨tail18,rfl,rfl,tail18_ok,tail18_root.le⟩ (by decide +kernel)
  · exact span _ _ _ (q:=1000000) (c:=625393334187)
      ⟨tail19,rfl,rfl,tail19_ok,tail19_root.le⟩ (by decide +kernel)

theorem wide_drop (jet : Moment.Jet.cover 8 0 0 2 = true)
    {k m : ℕ} (hk : 44*(m+2) ≤ k+1) (lo' : 13 ≤ m+2) (hu : m+2 ≤ 19) :
    Drop (k+1) (m+2) := by
  have v := wide_span (m+2) lo' hu
  have hm : 4 ≤ m+2 := by omega
  obtain ⟨a,b,q,c,lo,hi,r,chart⟩ := v (k+1) hk (Or.inl rfl)
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨C⟩ := calibration k m
  have low := Moment.estimate_bound jet (by omega) hm C
  have l := r.1.1
  have h := margin_all (by omega : 0 < a) lo hm r.1.2
  unfold allowed at h
  push_cast at h
  have g := div_pos (size_pos (by positivity : 0 < (k+1:ℝ))
    (by positivity : 0 < (m+2:ℝ))) (show (0:ℝ)<400 by norm_num)
  have e : c/(S:ℝ) < deficit C.t := by linarith only [g,h,low]
  have d := cost_bound C hi r.2 e chart
  apply transfer C
  unfold saving
  linarith only [low,d,h]

end
end Prophet58.Affine.Grid
