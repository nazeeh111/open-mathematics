import Prophet58.EnvelopeSteps

/-! A finite upper quantile realizes the desired longer prophet value.
Solve for the probability t of the top atom, keeping the two premium
masses fixed. The endpoint t = 0 is used only in a polynomial bound. -/
namespace Prophet58.CurveTransfer
noncomputable section
open Beta Threshold Set Filter Topology

def traceValue (K N : ℕ) (A u z D t : ℝ) :=
  (D-A*capped u N K)*t-z*capped t N K

theorem solve {k N : ℕ} {A u z D : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hz : 0 < z) (he : A*u+z = 1)
    (small : (k:ℝ)+1 < u*D)
    (large : D < A*capped u N (k+1)+z*N) :
    ∃ t ∈ Ioo (0:ℝ) u, A*capped u N (k+1)+(z/t)*capped t N (k+1) = D := by
  let f := traceValue (k+1) N A u z D
  have at_u : 0 < f u := by
    have b := cap_slots (Ioo_subset_Icc_self hu) N (k+1)
    rw [Nat.cast_succ] at b
    unfold f traceValue
    linarith only [small,b,congrArg (fun x => x*capped u N (k+1)) he]
  have h : ∀ᶠ t in 𝓝 (0:ℝ),
      D-A*capped u N (k+1) < z*N*(1-(N:ℝ)*t) := by
    have h₁ : Continuous (fun t : ℝ => z*N*(1-(N:ℝ)*t)) := by fun_prop
    have h₂ : D-A*capped u N (k+1) < z*N*(1-(N:ℝ)*0) := by
      linarith only [large]
    exact h₁.continuousAt.eventually (lt_mem_nhds h₂)
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < u :=
    (eventually_lt_nhds hu.1).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨l,⟨hl,hlu⟩,e⟩ := ((hpos.and h₁).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  have at_l : f l < 0 := by
    have b := cap_lower (show l ∈ unit from ⟨hl.le,(hlu.trans hu.2).le⟩) N k
    unfold f traceValue
    linarith only [mul_lt_mul_of_pos_right e hl,mul_le_mul_of_nonneg_left b hz.le]
  have con : Continuous f := by
    unfold f traceValue
    exact (continuous_const.mul continuous_id').sub
      (continuous_const.mul (cap_cont N (k+1)))
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hlu.le con.continuousOn
    (show (0:ℝ) ∈ Icc (f l) (f u) from ⟨at_l.le,at_u.le⟩)
  have tpos := hl.trans_le ht.1
  have tu : t < u := lt_of_le_of_ne ht.2 (by
    rintro rfl
    exact at_u.ne eq.symm)
  refine ⟨t,⟨tpos,tu⟩,?_⟩
  unfold f traceValue at eq
  field_simp
  linarith only [eq]

end
end Prophet58.CurveTransfer
