import Prophet58.Early
import Prophet58.Recover

/-!
The value for measurable decisions and an arbitrary independent
private seed. At each time the action is a measurable subset of
the product space and is invariant under changes of future draws.
-/

namespace Prophet58.IID
noncomputable section
open MeasureTheory Set
open scoped Classical

variable {n k : ℕ} {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
  [IsProbabilityMeasure ν]

def withSeed (d : Fin n → Set (Ω × Word n)) (u : Ω) : Decisions n :=
  fun i => (fun w => (u,w)) ⁻¹' d i

def payout (d : Fin n → Set (Ω × Word n)) (p : Ω × Word n) : ℝ :=
  gain (withSeed d p.1) p.2

def seededRewards (L : Law) (n k : ℕ) : Set ℝ :=
  {v | ∃ d : Fin n → Set (Ω × Word n),
    (∀ i, MeasurableSet (d i)) ∧ (∀ᵐ u ∂ν, Adapted (withSeed d u) k) ∧
    (∫ p, payout d p ∂ν.prod (draws L n)) = v}

theorem payout_meas {d : Fin n → Set (Ω × Word n)} (h : ∀ i, MeasurableSet (d i)) :
    Measurable (payout d) := by
  unfold payout gain
  apply Finset.measurable_sum
  intro i _
  simpa only [withSeed,mem_preimage,Prod.mk.eta] using
    Measurable.ite (h i) ((measurable_pi_apply i).comp
      (measurable_snd : Measurable (fun p : Ω × Word n => p.2)))
      (measurable_const (a := (0:ℝ)))

theorem seeded_optimal (L : Law) (n k : ℕ) :
    IsGreatest (seededRewards ν L n k) (online L n k) := by
  constructor
  · obtain ⟨d,hd,eq⟩ := (decision_optimal L n k).1
    let a : Fin n → Set (Ω × Word n) := fun i => Prod.snd ⁻¹' d i
    have bm (i : Fin n) : MeasurableSet (a i) := measurable_snd (hd.borel i)
    have sa : ∀ u, Adapted (withSeed a u) k := fun _ => hd
    have h : Integrable (payout a) (ν.prod (draws L n)) := by
      have h₀ := (integrable_const (μ := ν) (1:ℝ)).mul_prod (hd.online_rule.integrable L)
      simpa only [one_mul] using h₀
    refine ⟨a,bm,Filter.Eventually.of_forall sa,?_⟩
    rw [integral_prod _ h]
    change (∫ _u, (∫ w, gain d w ∂draws L n) ∂ν) = _
    rw [eq,integral_const,measureReal_univ_eq_one,one_smul]
  · rintro _ ⟨d,hd,h,rfl⟩
    exact randomized_bound L ν (payout_meas hd) (h.mono fun _ ha => ha.online_rule)

def seededValue (k n : ℕ) := sInf (range fun L : Law =>
    sSup (seededRewards ν L n k) / (∫ w, sSup (topKSums w k) ∂draws L n))

theorem seeded_original (k n : ℕ) : seededValue ν k n = ratioInf k n := by
  unfold seededValue ratioInf
  apply congrArg sInf
  apply congrArg (fun f : Law → ℝ => range f)
  funext L
  rw [(seeded_optimal ν L n k).csSup_eq,(optimal L n k).csSup_eq]

theorem seeded_early {K : ℕ} (hk : 1 ≤ K) :
    3/(512*(K+1:ℝ)) ≤ seededValue ν K K - seededValue ν K (K+1) ∧
    3/(2800*(K+1:ℝ)) < seededValue ν K (K+1) - seededValue ν K (K+2) ∧
    1/(1500*(K+2:ℝ)) < seededValue ν K (K+2) - seededValue ν K (K+3) := by
  simp only [seeded_original]
  exact early hk

end
end Prophet58.IID
