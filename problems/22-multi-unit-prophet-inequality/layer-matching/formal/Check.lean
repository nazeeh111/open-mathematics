import Prophet58.MatchFixed

/-! Direct checks on the product experiment. The match compares the
expected count above every reward height. Each numerator takes its
own supremum over measurable decisions with a private seed. -/
namespace Prophet58.Match
noncomputable section
open MeasureTheory IID

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  {k n N : ℕ}

def directRatio (L : Law) (n k : ℕ) :=
  sSup (seededRewards ν L n k) / (∫ w, sSup (topKSums w k) ∂draws L n)

theorem direct_iff (hk : 0 < k) (hn : k ≤ n) (hN : n < N) :
    (∀ F G : Law, (∀ t : ℝ, 0 ≤ t →
      Beta.capped (freq F t) n k = Beta.capped (freq G t) N k) →
      directRatio ν G N k ≤ directRatio ν F n k) ↔ n=k ∨ k=1 ∧ n ∣ N :=
  ratio_classification ν hk hn hN

theorem adjacent (hk : 0 < k) (h : k < n) :
    ∃ F G : Offer, F.h = G.h ∧ Matches k n (n+1) F.law G.law ∧
      (∫ w, sSup (topKSums w k) ∂draws F.law n) =
      (∫ w, sSup (topKSums w k) ∂draws G.law (n+1)) ∧
      directRatio ν F.law n k < directRatio ν G.law (n+1) k := by
  have u : ¬(n=k ∨ k=1 ∧ n ∣ n+1) := by
    rintro (rfl|⟨rfl,p⟩)
    · omega
    have v := (Nat.dvd_add_right (dvd_refl n)).mp p
    exact (not_le.mpr h) (Nat.le_of_dvd (by decide) v)
  simp only [original_prophet _ h.le,original_prophet _ (show k ≤ n+1 by omega)]
  exact strict_increase ν hk h.le (Nat.lt_succ_self n) u

theorem one_law (hk : 0 < k) :
    ∃ F : Offer, ∀ n : ℕ, k < n →
      directRatio ν F.law n k < directRatio ν F.law (n+1) k := by
  let s := 1/(12*k:ℝ)
  have a : 0 < s := by unfold s;positivity
  have b : k*s ≤ 1/12 := by
    unfold s
    have p : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    exact le_of_eq (by field_simp; ring)
  exact ⟨exampleLaw hk a b,fun _ h => (fixed ν hk a b h).2.2⟩

end
end Prophet58.Match

#check Prophet58.Match.direct_iff
#check Prophet58.Match.adjacent
#check Prophet58.Match.one_law
#check Prophet58.Match.fixed

#print axioms Prophet58.IID.seeded_optimal
#print axioms Prophet58.IID.original_prophet
#print axioms Prophet58.Match.Matches.equal
#print axioms Prophet58.Match.factor
#print axioms Prophet58.Match.Offer.high_only
#print axioms Prophet58.Match.Offer.improved
#print axioms Prophet58.Match.separation
#print axioms Prophet58.Match.group
#print axioms Prophet58.Match.choose_constants
#print axioms Prophet58.Match.existence
#print axioms Prophet58.Match.Point.solution
#print axioms Prophet58.Match.Point.comparison
#print axioms Prophet58.Match.Point.strict
#print axioms Prophet58.Match.obstruction
#print axioms Prophet58.Match.characterization
#print axioms Prophet58.Match.ratio_classification
#print axioms Prophet58.Match.strict_increase
#print axioms Prophet58.Match.Offer.layers
#print axioms Prophet58.Match.Offer.contracts
#print axioms Prophet58.Match.fixed
#print axioms Prophet58.Match.direct_iff
#print axioms Prophet58.Match.adjacent
#print axioms Prophet58.Match.one_law
