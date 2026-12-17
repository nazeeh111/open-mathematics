import Prophet58.DifferenceWitness

/-! Strict local extrema of normalized drops for the actual infima. -/

namespace Prophet58.IID
noncomputable section
open Difference
set_option maxHeartbeats 4000000

def scaledTwo (n : ℕ) : ℝ :=
  (n:ℝ)*(n+1)*(ratioInf 2 n - ratioInf 2 (n+1))

theorem turn5 :
    26976/100000 < scaledTwo 5 ∧ scaledTwo 5 < 26977/100000 := by
  have h := abs_le.mp (ratio at5)
  have g := abs_le.mp (ratio at6)
  norm_num [scaledTwo, Band.real, Band.base] at h g ⊢
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

theorem turn6 :
    28428/100000 < scaledTwo 6 ∧ scaledTwo 6 < 28429/100000 := by
  have h := abs_le.mp (ratio at6)
  have g := abs_le.mp (ratio at7)
  norm_num [scaledTwo, Band.real, Band.base] at h g ⊢
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

theorem turn7 :
    27975/100000 < scaledTwo 7 ∧ scaledTwo 7 < 27976/100000 := by
  have h := abs_le.mp (ratio at7)
  have g := abs_le.mp (ratio at8)
  norm_num [scaledTwo, Band.real, Band.base] at h g ⊢
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

theorem turn8 :
    26873/100000 < scaledTwo 8 ∧ scaledTwo 8 < 26874/100000 := by
  have h := abs_le.mp (ratio at8)
  have g := abs_le.mp (ratio at9)
  norm_num [scaledTwo, Band.real, Band.base] at h g ⊢
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

theorem turn9 :
    27944/100000 < scaledTwo 9 ∧ scaledTwo 9 < 27945/100000 := by
  have h := abs_le.mp (ratio at9)
  have g := abs_le.mp (ratio at10)
  norm_num [scaledTwo, Band.real, Band.base] at h g ⊢
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

theorem normalized_extrema :
    scaledTwo 5 < scaledTwo 6 ∧ scaledTwo 6 > scaledTwo 7 ∧
      scaledTwo 7 > scaledTwo 8 ∧ scaledTwo 8 < scaledTwo 9 := by
  rcases turn5 with ⟨_,a⟩
  rcases turn6 with ⟨b,_⟩
  rcases turn7 with ⟨c,d⟩
  rcases turn8 with ⟨_,e⟩
  rcases turn9 with ⟨f,_⟩
  exact ⟨a.trans (lt_trans (by norm_num) b), d.trans (lt_trans (by norm_num) b),
    e.trans (lt_trans (by norm_num) c), e.trans (lt_trans (by norm_num) f)⟩

theorem high6 : 276/1000 < scaledTwo 6 := lt_trans (by norm_num) turn6.1
theorem low8 : scaledTwo 8 < 269/1000 := turn8.2.trans (by norm_num)

theorem normalized_seed {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] :
    let S (n : ℕ) := (n:ℝ)*(n+1)*(seededValue ν 2 n-seededValue ν 2 (n+1))
    S 5 < S 6 ∧ S 6 > S 7 ∧ S 7 > S 8 ∧ S 8 < S 9 := by
  simp only [seeded_original]
  exact normalized_extrema

end
end Prophet58.IID
