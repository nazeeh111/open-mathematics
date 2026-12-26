import Prophet58.SkewBranch

/-! Pathwise choices of the two clocks are supplied to the induction
hypotheses only after the incoming parameters have been fixed. -/
namespace Prophet58.Skew
noncomputable section
variable {m b : ℕ} {a h s cap y v A : ℝ} {T : Tree}

theorem walk (ha : 0 < a) (hb : a < 1) (hh : 0 < h) (hu : h ≤ 1/25)
    (hm : 1/(m+2:ℝ)=a*h^2) (hs : s=a*(1-a)*h)
    (tree : Valid (m+2) cap (feedback m) b y T) (q : allowed m a h y v A) :
    h*cost y T ≤ estimate b a h y v A+sumFee (fee a h s) T := by
  induction tree generalizing v A with
  | @full b y _ hy hy' =>
    rw [cost,mul_zero,sumFee,add_zero]
    exact (end_bound ha hb hh hu hy hy' q b).1
  | @forced y j c hy hy' =>
    rw [cost,sumFee,add_zero]
    simpa only [Nat.cast_zero,sub_zero] using (end_bound ha hb hh hu hy hy' q 0).2
  | @step b y p w l r hy hy' hp hc hq hf rule vl vr il ir =>
    rcases rule with e|⟨_,e,f⟩
    · obtain ⟨_,_,_,_,i,j,t⟩ := branch ha hb hh hu hm hs hp hq vl.range.1 vl.range.2
        rfl e hy' b q
      have z := mix_mono hp.le hq.le (il i) (ir j)
      rw [cost,sumFee]
      unfold mix at t z ⊢
      linarith only [z,t]
    · have ls := sum_nonneg vl (g := fee a h s) (fun _ _ _ => fee_nn hb _ _ _)
      have rs := sum_nonneg vr (g := fee a h s) (fun _ _ _ => fee_nn hb _ _ _)
      simp only [cost,zero_cost vl e,zero_cost vr f,mul_zero,sumFee,mix,add_zero]
      exact add_nonneg (end_bound ha hb hh hu hy hy' q _).1 (add_nonneg (fee_nn hb _ _ _)
        (add_nonneg (mul_nonneg hp.le ls) (mul_nonneg (sub_nonneg.mpr hq.le) rs)))

end
end Prophet58.Skew
