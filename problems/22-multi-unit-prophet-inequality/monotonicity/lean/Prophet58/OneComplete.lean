import Prophet58.OneDP
import Prophet58.FirstDrop
import Prophet58.Seed

/-! Strict comparison on product-law infima for a single slot. -/

namespace Prophet58.One
noncomputable section
open Threshold Real

theorem improve {m : ℕ} (A : Maximizer 0 m) (B : Maximizer 0 (m+1)) :
    supply 0 m A.f < supply 0 (m+1) B.f := by
  let g := A.f ∘ move m
  have hg : Continuous g := A.cont.comp (continuous_move m)
  have h := B.certificate g (matrix g) hg (supports hg _ _)
  have q := finite m A.cont
    (fun _ hp => ⟨A.nn.trans (A.mono hp.1),A.mono hp.2⟩) A.strict
  have r : dp A.f (m+2) 1 = 1 := by
    rw [show m+2=0+1+(m+1) by omega]
    exact A.root
  have d : matrix g 0 (m+1+1) = dp g (m+3) 1 := by
    rw [matrix,show 0+1+(m+1+1)=m+3 by omega]
  rw [d] at h
  rw [r,mul_one] at q
  have z := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ m+2)
  have eq : (m+2:ℝ)*supply 0 (m+1) g = (m+3:ℝ)*supply 0 m A.f :=
    supply_move m A.cont
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ m+3)
  change (m+2:ℝ)*dp g (m+3) 1 < (m+3:ℝ) at q
  linarith only [z,eq,mul_lt_mul_of_pos_left q B.fee_pos]

theorem drop (m : ℕ) : val 1 (m+3) < val 1 (m+2) := by
  obtain ⟨A⟩ := maximizer 0 m
  obtain ⟨B⟩ := maximizer 0 (m+1)
  rw [show m+3=0+(m+1)+2 by omega,show m+2=0+m+2 by omega,B.sharp,A.sharp]
  exact inv_lt_inv₀ B.fee_pos A.fee_pos |>.mpr (improve A B)

end
end Prophet58.One

namespace Prophet58.IID
noncomputable section
open Filter Topology

theorem one_decreasing {T : ℕ} (h : 1 ≤ T) :
    ratioInf 1 (T+1) < ratioInf 1 T := by
  rcases eq_or_lt_of_le h with e|h'
  · subst T
    exact sub_pos.mp ((by norm_num : (0:ℝ) < 3/(512*((1:ℕ)+1:ℝ))).trans_le
      (First.original_drop (K := 1) le_rfl))
  rw [original h,original (by omega : 1 ≤ T+1)]
  obtain ⟨m,e⟩ : ∃ m, T=m+2 := ⟨T-2,by omega⟩
  rw [e]
  exact One.drop m

theorem one_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] {T : ℕ} (h : 1 ≤ T) :
    seededValue ν 1 (T+1) < seededValue ν 1 T := by
  rw [seeded_original,seeded_original]
  exact one_decreasing h

end
end Prophet58.IID
