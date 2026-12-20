import Prophet58.AffineSpan
import Prophet58.ChannelAff13
import Prophet58.ChannelAff14

/-! Two extra grids at the small rejection end. Their last admissible
capacity is unbounded. -/
namespace Prophet58.Affine.Grid
noncomputable section

theorem tail_span (M : ℕ) (h : M=13 ∨ M=14) : Span M 125000 0 := by
  rcases h with rfl|rfl
  · exact span _ _ _ (q:=1000000) (c:=509616983053)
      ⟨tail13,rfl,rfl,tail13_ok,tail13_root.le⟩ (by decide +kernel)
  · exact span _ _ _ (q:=1000000) (c:=530704103884)
      ⟨tail14,rfl,rfl,tail14_ok,tail14_root.le⟩ (by decide +kernel)

theorem tail_drop (jet : Moment.Jet.cover 8 0 0 2 = true)
    {k m : ℕ} (hk : 125000 ≤ k+1) (hs : m+2=13 ∨ m+2=14) :
    Drop (k+1) (m+2) := by
  have v := tail_span (m+2) hs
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
