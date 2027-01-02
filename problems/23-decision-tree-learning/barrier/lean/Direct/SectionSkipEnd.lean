import Direct.SectionSkipDesign
import Direct.SectionDepth

/-!
# Learning overlapping hidden gates from one common rank witness

Public parameters and the ambient coordinate type determine a single
set of samples. They work for every choice of logical rule, hidden
groups and gate functions meeting the hypotheses. Every call made by
the membership procedure is recorded, including calls used to find
the questions to ask when fitting the output tree.
-/

open Finset UniformBarrier
namespace Direct.Section.Skip
open Repetition.Cut

variable {I J : Type} [Fintype I] [LinearOrder I] [DecidableEq J] [Fintype J]
    {s b k Δ : ℕ} {ε : ℚ} {P : Samples I} {B : J → Finset I}
    {G : J → Input I → Bool} {H : Input J → Bool}

/-- The logical comparison can be inferred from the rank promise. -/
theorem Prepared.from_rank (hk : 2 ≤ k) (pos : 0 < ε)
    (ready : Prepared P s (Nat.log 2 s / (k-1)) b Δ ε)
    (raw : DT I) (size : raw.leaves ≤ s) (uses : Uses B G) (force : Forces B G)
    (width : ∀ j, (B j).card ≤ b) (degree : ∀ j, (neighbors B j).card ≤ Δ)
    (comp : ∀ x, raw.run x = H (fun j => G j x)) (up : Monotone H)
    (gatesUp : ∀ j, Monotone (G j)) (base : Input I)
    (ranks : ∀ j, Depth.RankAtLeast (Depth.residual B G base j) k) :
    let q := Nat.log 2 s / (k-1)
    Accurate raw.run (q*b) s ε (P.learn s q b Δ ε raw.run) ∧
    ∀ F, ((P.data q b Δ ε raw.run F).length : ℚ) ≤
      Price.catalogueCap b (Δ*b) (activityFloor q b Δ ε) := by
  obtain ⟨t, _, tree, dep⟩ := Depth.baseline (B := B) (G := G) uses base hk ranks raw size comp
  exact ready.correct pos raw size uses force width degree comp up gatesUp t tree dep

/-- Uniform finite theorem. The program needs no earlier transcript.
The sample and support-list bounds concern four public samples and the
lists on the true target. The call bound also covers intermediate cache
predictions. No running-time assertion is made here. -/
theorem deterministic (I : Type) [Fintype I] [LinearOrder I] (s b Δ : ℕ)
    (hk : 2 ≤ k) (pos : 0 < ε) :
    let q := Nat.log 2 s / (k-1)
    ∃ P : Samples I, Prepared P s q b Δ ε ∧ SampleBounds P s q b Δ ε ∧
      (∀ f, (P.learn s q b Δ ε f).2.length ≤ (Fintype.card I + 1)*s) ∧
      (∀ f g, (∀ x ∈ (P.learn s q b Δ ε f).2, f x = g x) →
        P.learn s q b Δ ε f = P.learn s q b Δ ε g) ∧
      ∀ (J : Type) [DecidableEq J] [Fintype J] (B : J → Finset I)
        (G : J → Input I → Bool) (H : Input J → Bool) (raw : DT I),
        raw.leaves ≤ s → Uses B G → Forces B G →
        (∀ j, (B j).card ≤ b) → (∀ j, (neighbors B j).card ≤ Δ) →
        (∀ x, raw.run x = H (fun j => G j x)) → Monotone H →
        (∀ j, Monotone (G j)) → ∀ base : Input I,
        (∀ j, Depth.RankAtLeast (Depth.residual B G base j) k) →
          Accurate raw.run (q*b) s ε (P.learn s q b Δ ε raw.run) ∧
          ∀ F, ((P.data q b Δ ε raw.run F).length : ℚ) ≤
            Price.catalogueCap b (Δ*b) (activityFloor q b Δ ε) := by
  obtain ⟨P, ready, bounds⟩ := exists_prepared I s (Nat.log 2 s / (k-1)) b Δ pos
  refine ⟨P, ready, bounds, P.call_limit _ _ _ _ _, fun _ _ h => Samples.replay h, ?_⟩
  intro J _ _ B G H raw size uses force width degree comp up gatesUp base ranks
  exact ready.from_rank hk pos raw size uses force width degree comp up gatesUp base ranks

end Direct.Section.Skip
