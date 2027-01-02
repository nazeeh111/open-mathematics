import Direct.SectionSkipEnd
import Direct.SectionDepthIndividual
import Direct.SectionEdgeSample
import Direct.SectionGrowthStages
import Direct.SectionTransferTotal
import Direct.SectionMaskRejection

/-!
# Independent consumers for the hidden group learner

Choose all four samples before the oracle, comparison or hidden
decomposition. The output tree, its error on the entire cube and the
label transcript are those of the given program. The proof gives
finite counts. It does not formalize a machine time bound.
-/

open Finset UniformBarrier Direct.Section
open Direct.Repetition.Cut Direct.Repetition.Prune
namespace CheckSection

section

variable {I J : Type} [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
theorem logical [DecidableEq J] (B : J → Finset I) (G : J → Input I → Bool) (H : Input J → Bool)
    (s k : ℕ) (hk : 2 ≤ k) (base : Input I)
    (depend : ∀ j x y, (∀ i ∈ B j, x i = y i) → G j x = G j y)
    (hard : ∀ j, Depth.RankAtLeast (Depth.residual B G base j) k)
    (raw : DT I) (bound : raw.leaves ≤ s)
    (eq : ∀ x, raw.run x = H (fun j => G j x)) :
    ∃ t : DT J, Fresh t blank ∧ t.run = H ∧ depth t ≤ Nat.log 2 s / (k-1) :=
  Depth.baseline (B := B) (G := G) depend base hk hard raw bound eq

theorem unions (E : Finset (Input I)) (A : Finset (Finset I)) (p q b : ℕ)
    (apart : (A : Set (Finset I)).PairwiseDisjoint id)
    (proper : ∀ C ∈ A, ∃ u, u ∉ Price.projection E C)
    (density : p * 2 ^ Fintype.card I ≤ q * E.card) :
    (Price.small A card b).card * p ≤ 2 ^ b * q :=
  Price.small_bound apart proper density b

theorem active (f : Input I → Bool) (B : Finset I) (i : I) (b : ℕ)
    (sw : Splice.Switch f B) (mem : i ∈ B) (relevant : Splice.Essential f i)
    (size : B.card ≤ b) :
    Splice.activity f B ≤ Splice.edgeDensity f i * 2^(b - 1) :=
  sw.activity_le mem relevant size

theorem replacement (f prediction : Input I → Bool) (F : Face I) (S : Finset I)
    (free : ∀ i ∈ S, F i = none) :
    ∃ w, Skip.loss f F (Skip.virtualize S w prediction) ≤
      Skip.loss f F prediction + (∑ i ∈ S, influence f F i) / 2 :=
  Skip.fixed_word f prediction free

end

/-- The threshold for discovering groups needs no gate or exterior pins as input. -/
theorem samples (I : Type) [Fintype I] [LinearOrder I] (s q b Δ : ℕ)
    (ε : ℚ) (pos : 0 < ε) :
    ∃ P : Skip.Samples I, Skip.Prepared P s q b Δ ε ∧
      (P.e : ℚ) ≤ Price.sampleCap (Fintype.card I)
        (Price.edgeTolerance (q*b) b (Skip.activityFloor q b Δ ε)) ∧
      (P.a : ℚ) ≤ Price.sampleCap (Fintype.card (I ⊕ I)) (1 / 2^(6*(q*b)+1)) ∧
      (P.m : ℚ) ≤ Price.sampleCap (Fintype.card (I ⊕ I))
        (Price.maskTolerance (q*b) b (Δ*b) (Skip.activityFloor q b Δ ε)) ∧
      (P.n : ℚ) ≤ Price.sampleCap (Fintype.card I) (Skip.precision s ε) :=
  Skip.exists_prepared I s q b Δ pos

/-- Cost of searching the ordinary splits once the support lists are available. -/
theorem table_entries {I : Type} [Fintype I] [LinearOrder I] {m : ℕ}
    (data : Face I → List (Finset I)) (small : ∀ F, (data F).length ≤ m)
    {n : ℕ} (W : Fin n → Input I) (q b Δ : ℕ) (f : Input I → Bool) :
    let L := Skip.table (Skip.batchMenu data b (Δ+1)) q blank
    let M := ((m+1)^(Δ+1) * 2^((Δ+1)*b) * 3^b + 1)^q + 1
    let ans := Fit.answers (Fit.questions L W) f
    (Fit.questions L W).length ≤ M * n ∧
    Fit.entries (Fit.faces L) (Fit.cost W ans) (q*b) (2^(q*b)) ≤ M * 2^(q*b) :=
  Skip.train_counts small W q b Δ f

theorem labels {I : Type} [Fintype I] [LinearOrder I] (f : Input I → Bool)
    (d s : ℕ) (ε : ℚ) (out : DT I × List (Input I))
    (h : Skip.Accurate f d s ε out) :
    Fresh out.1 blank ∧ depth out.1 ≤ d ∧ out.1.leaves ≤ 2^d ∧
    ((univ.filter fun x => f x ≠ out.1.run x).card : ℚ) / Fintype.card (Input I) ≤ ε/2 ∧
    out.2.length ≤ (Fintype.card I + 1)*s := by
  obtain ⟨fresh, dep, leaves, err, count⟩ := h
  rw [dist_card] at err
  exact ⟨fresh, dep, leaves, err, count⟩

/-- Statement on the complete Boolean cube. Only the numerical bounds,
samples and membership oracle enter the program. In particular the witness
for rank is one common assignment for all gates. -/
theorem accepted (I : Type) [Fintype I] [LinearOrder I] (s b k Δ : ℕ)
    (ε : ℚ) (hk : 2 ≤ k) (pos : 0 < ε) :
    let q := Nat.log 2 s / (k-1)
    ∃ P : Skip.Samples I, Skip.Prepared P s q b Δ ε ∧ Skip.SampleBounds P s q b Δ ε ∧
      (∀ f, (P.learn s q b Δ ε f).2.length ≤ (Fintype.card I + 1)*s) ∧
      (∀ f g, (∀ x ∈ (P.learn s q b Δ ε f).2, f x = g x) →
        P.learn s q b Δ ε f = P.learn s q b Δ ε g) ∧
      ∀ (J : Type) [DecidableEq J] [Fintype J] (B : J → Finset I)
        (G : J → Input I → Bool) (H : Input J → Bool) (raw : DT I),
        raw.leaves ≤ s → Skip.Uses B G → Skip.Forces B G →
        (∀ j, (B j).card ≤ b) → (∀ j, (Skip.neighbors B j).card ≤ Δ) →
        (∀ x, raw.run x = H (fun j => G j x)) → Monotone H →
        (∀ j, Monotone (G j)) → ∀ base : Input I,
        (∀ j, Depth.RankAtLeast (Depth.residual B G base j) k) →
          Skip.Accurate raw.run (q*b) s ε (P.learn s q b Δ ε raw.run) ∧
          ∀ F, ((P.data q b Δ ε raw.run F).length : ℚ) ≤
            Price.catalogueCap b (Δ*b) (Skip.activityFloor q b Δ ε) :=
  Skip.deterministic I s b Δ hk pos

end CheckSection

#print axioms CheckSection.logical
#print axioms CheckSection.unions
#print axioms CheckSection.active
#print axioms CheckSection.replacement
#print axioms CheckSection.samples
#print axioms CheckSection.table_entries
#print axioms CheckSection.labels
#print axioms CheckSection.accepted
