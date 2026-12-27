import Prophet58.HeightSample
import Prophet58.MatchTheory
import Prophet58.Seed

/-! The cap is relative to the expectation of the input law. The two
objectives in the ratio are the original product-space experiments. -/
namespace Prophet58.Height
noncomputable section
open Set MeasureTheory Threshold IID
variable {k n : ℕ} {B : ℝ}

def Within (B : ℝ) (L : Law) := ∀ᵐ x ∂L.μ, x ≤ B * mean L

def score (k n : ℕ) (L : Law) :=
  sSup (rewards L n k) / (∫ w, sSup (topKSums w k) ∂draws L n)

def cappedInf (k n : ℕ) (B : ℝ) :=
  sInf (range fun L : {D : Law // Within B D} => score k n L.val)

theorem sample_within (D : Sample) (h : ∀ i, D.atoms i ≤ B * mean D.law) :
    Within B D.law := by
  change ∀ᵐ x ∂initial D.atoms D.size D.size, x ≤ B * mean D.law
  rw [ae_iff,initial,Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp [Measure.dirac_apply,indicator,h]

theorem sample_exists (hb : 1 ≤ B) :
    ∃ D : Sample, ∀ i, D.atoms i ≤ B * mean D.law := by
  obtain ⟨A⟩ := maximizer 0 0
  let C : Cut 0 0 := ⟨A,B,hb⟩
  exact ⟨C.sample 0,C.capped 0⟩

theorem score_eq (hn : k ≤ n) (L : Law) :
    score k n L = online L n k / prophet L n k := by
  rw [score,(optimal L n k).csSup_eq,original_prophet L hn]

theorem score_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (k n : ℕ) (L : Law) :
    sSup (seededRewards ν L n k) / (∫ w, sSup (topKSums w k) ∂draws L n) =
      score k n L := by
  rw [score,(seeded_optimal ν L n k).csSup_eq,(optimal L n k).csSup_eq]

theorem score_bounds (hk : 1 ≤ k) (hn : k ≤ n) (L : Law) :
    ratioInf k n ≤ score k n L ∧ score k n L ≤ 1 := by
  rw [score_eq hn,original hn]
  cases k with
  | zero => omega
  | succ k =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨val_upper L n k,?_⟩
      rw [div_le_iff₀ (L.positive.trans_le (prophet_min L n k)),one_mul]
      exact Match.online_le _ _ _

theorem cap_upper (hk : 1 ≤ k) (hn : k ≤ n) {L : Law} (h : Within B L) :
    cappedInf k n B ≤ score k n L := by
  apply csInf_le _ (mem_range_self (⟨L,h⟩ : {D : Law // Within B D}))
  refine ⟨ratioInf k n,?_⟩
  rintro _ ⟨D,rfl⟩
  exact (score_bounds hk hn D.val).1

theorem cap_bounds (hk : 1 ≤ k) (hn : k ≤ n) (hb : 1 ≤ B) :
    ratioInf k n ≤ cappedInf k n B ∧ cappedInf k n B ≤ 1 := by
  obtain ⟨D,h⟩ := sample_exists hb
  have u := sample_within D h
  refine ⟨?_,(cap_upper hk hn u).trans (score_bounds hk hn D.law).2⟩
  apply le_csInf
  · exact ⟨_,⟨D.law,u⟩,rfl⟩
  rintro _ ⟨L,rfl⟩
  exact (score_bounds hk hn L.val).1

theorem inf_le_one (hk : 1 ≤ k) (hn : k ≤ n) : ratioInf k n ≤ 1 := by
  obtain ⟨L⟩ := unit_member
  exact (score_bounds hk hn L).1.trans (score_bounds hk hn L).2

end
end Prophet58.Height
