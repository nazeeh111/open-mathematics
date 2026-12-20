import Scores
import Extremal
import Lean.Util.CollectAxioms

/-!
An independent consumer of the flag-homology calculation. No rank,
component count, outcome sequence or computational hypothesis is an input
to the refutation. The proposed class is nonempty and the same competing
edge order works over every coefficient field.
-/

namespace FlagPersistence

/-- The twelve-vertex instance of Conjecture 34. Even allowing the
proponent to choose a different representative for each field, some
Section 7 representative would have to dominate every edge permutation. -/
def proposedOptimum (K : Type*) [Field K] : Prop :=
  ∃ b : List Edge, SectionSevenOrder b ∧
    ∀ w : List Edge, w.Perm edges → total K w ≤ total K b

theorem sectionSeven_value (K : Type*) [Field K] {b : List Edge} (hb : SectionSevenOrder b) :
    total K b = 519 := by
  unfold total
  rw [same_trace K hb]
  exact sectionSeven_total K

theorem beers_botnan_counterexample (K : Type*) [Field K] :
    SectionSevenOrder sectionSeven ∧ competitor.Perm edges ∧ total K competitor = 520 ∧
    (∀ b, SectionSevenOrder b → total K b = 519 ∧ total K b < total K competitor) ∧
    ¬ proposedOptimum K := by
  refine ⟨reference_mem, orders_valid.2.1, competitor_total K, ?_, ?_⟩
  · intro b hb
    rw [sectionSeven_value K hb, competitor_total K]
    decide
  · rintro ⟨b, hb, hmax⟩
    have h := hmax competitor orders_valid.2.1
    rw [competitor_total, sectionSeven_value K hb] at h
    omega

/-- The downstream type spells out both the edge permutations and the
allowed fiberwise isomorphisms of all 56 prescribed nonempty snapshots. -/
example (k : Type*) [Field k] :
    ∃ w : List (Fin 12 × Fin 12), w.Perm edges ∧ (traceFrom k 0 w).sum = 520 ∧
      ∀ b : List (Fin 12 × Fin 12), b.Perm edges →
        (∀ m : ℕ, 1 ≤ m → m ≤ 56 →
          ∃ f : Equiv.Perm (Fin 12), ∀ x y,
            Adj (graphOf (sectionSeven.take m)) x y ↔ Adj (graphOf (b.take m)) (f x) (f y)) →
        (traceFrom k 0 b).sum = 519 ∧ (traceFrom k 0 b).sum < (traceFrom k 0 w).sum := by
  obtain ⟨_, h, hw, all, _⟩ := beers_botnan_counterexample k
  exact ⟨competitor, h, hw, fun b p f => all b ⟨p, f⟩⟩

#print axioms orders_valid
#print axioms check_sound
#print axioms sectionSeven_checked
#print axioms competitor_checked
#print axioms same_trace
#print axioms beers_botnan_counterexample

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``orders_valid, ``check_sound, ``sectionSeven_checked, ``competitor_checked,
      ``same_trace, ``beers_botnan_counterexample] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end FlagPersistence
