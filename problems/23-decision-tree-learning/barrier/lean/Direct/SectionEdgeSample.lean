import Direct.SectionEdgeFind
import Direct.SectionSpliceWords
import Direct.SectionDepth

/-!
# Many successful trials from fixed samples

The prescription is a single subcube. Estimating its mass suffices
even though the sweep itself reads labels adaptively. Repeated sample
rows contribute according to their multiplicity.
-/

open Finset UniformBarrier
namespace Direct.Section.Edge
open Splice Skip Repetition.Prune

def tolerance (r : ℕ) : ℚ := 1 / 2^(r+1)

variable {X : Type} [DecidableEq X] [Fintype X] {r m : ℕ} {W : Fin m → Input X}

/-- The indices hitting one prescribed word fill at least the fraction
`1 / 2^(r+1)` of the sample. -/
theorem hits (reg : Direct.Fit.Regular W (tolerance r)) {S : Finset X}
    (size : S.card ≤ r) (w : Input X) :
    ∃ R : Finset (Fin m), m ≤ R.card * 2^(r+1) ∧ ∀ a ∈ R, Agrees S (W a) w := by
  classical
  let C := univ.filter fun x => Agrees S x w
  let R := univ.filter fun a => W a ∈ C
  have mem (x : Input X) : x ∈ C ↔ Agrees S x w := by simp [C]
  have cell : Cell C S := by
    intro x hx y
    rw [mem]
    have eq := (mem x).mp hx
    exact ⟨fun h i hi => (h i hi).trans (eq i hi).symm,
      fun h i hi => (h i hi).trans (eq i hi)⟩
  have count : Fintype.card (Input X) ≤ C.card * 2^r := by
    rw [← card_univ]
    apply (refill_bound univ C S w ?_).trans
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) size)
    · exact fun _ _ => (mem _).mpr fun i hi => by simp [overwrite, hi]
  let bit : Input X → ℚ := fun x => if x ∈ C then 1 else 0
  have lower : 1 / (2:ℚ)^r ≤ avg bit := by
    unfold avg bit
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have same : univ.filter (fun y => y ∈ C) = C := by ext; simp
    rw [same, div_le_div_iff₀ (by positivity) (volume_pos X), one_mul]
    exact_mod_cast count
  have err : |Direct.Fit.empirical W bit - avg bit| ≤ tolerance r := reg.cell _ _ cell
  have half : 2 * tolerance r = 1 / (2:ℚ)^r := by
    unfold tolerance
    rw [pow_succ]
    ring
  have rate : tolerance r ≤ Direct.Fit.empirical W bit := by
    linarith only [lower, (abs_le.mp err).1, half]
  have observed : Direct.Fit.empirical W bit = R.card / (m : ℚ) := by
    unfold Direct.Fit.empirical bit R
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Fintype.card_fin]
  have pos : 0 < m := by
    haveI := reg.nonempty
    simpa using Fintype.card_pos (α := Fin m)
  rw [observed, tolerance, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at rate
  exact ⟨R, by exact_mod_cast rate, fun a ha => (mem _).mp (mem_filter.mp ha).2⟩

variable {I J : Type} [DecidableEq I] [Fintype I] {n d b Δ : ℕ}
    {V : Fin n → Input I} {T : Fin m → Tape I}

structure Ready (V : Fin n → Input I) (T : Fin m → Tape I) (d b Δ : ℕ) : Prop where
  words : Universal V (2*d)
  tapes : Direct.Fit.Regular T (tolerance (strength b Δ))

/-- Both samples are chosen before the target and the hidden formula. -/
theorem deterministic (I : Type) [DecidableEq I] [Fintype I] (d b Δ : ℕ) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      (n : ℚ) ≤ (2 * max 1 ((Fintype.card I : ℚ) / tolerance (2*d)))^2 ∧
      (m : ℚ) ≤ (2 * max 1 ((Fintype.card (I × Fin 3) : ℚ) / tolerance (strength b Δ)))^2 ∧
      ∃ (V : Fin n → Input I) (T : Fin m → Tape I), Ready V T d b Δ := by
  obtain ⟨n, hn, sn, V, words⟩ := exists_universal I (2*d)
  obtain ⟨m, hm, sm, T, tapes⟩ := Direct.Fit.exists_regular_sample (I × Fin 3)
    (show 0 < tolerance (strength b Δ) by unfold tolerance; positivity)
  exact ⟨n, m, hn, hm, sn, sm, V, T, words, tapes⟩

variable [DecidableEq J] [Fintype J] {f : Event I} {order : List I}
    {B : J → Finset I} {G : J → Event I} {H : Event J} {j : J}

/-- Each logical slot has a single private anchor at which the algorithm
returns faces exposing its entire gate on the stated fraction of trials. -/
theorem Ready.frequent (sample : Ready V T d b Δ) (r : Realizes B G H f)
    (used : Essential H j) (c : Certified f d) (all : ∀ i, i ∈ order)
    (width : ∀ k, (B k).card ≤ b) (few : (neighbors B j).card ≤ Δ) :
    ∃ v, Depth.exclusive B j v ∧ ∃ R : Finset (Fin m),
      m ≤ R.card * 2^(strength b Δ+1) ∧ ∀ a ∈ R,
      ∃ F, run V f v (T a) order = some F ∧ Exposes f (G j) (B j) F := by
  obtain ⟨v, ex, w, ok⟩ := r.good_trials used c sample.words all
  obtain ⟨R, size, holds⟩ := hits sample.tapes (positions_bound width few) w
  exact ⟨v, ex, R, size, fun a ha => ok _ (holds a ha)⟩

/-- Apply the depth reduction to an arbitrary comparison tree with the
leaf budget. The tree and common setting occur only in the proof. -/
theorem Ready.from_rank {s k : ℕ}
    (sample : Ready V T ((Nat.log 2 s / (k - 1)) * b) b Δ)
    (r : Realizes B G H f) (used : ∀ j, Essential H j) (all : ∀ i, i ∈ order)
    (width : ∀ j, (B j).card ≤ b) (few : ∀ j, (neighbors B j).card ≤ Δ)
    (base : Input I) (hk : 2 ≤ k)
    (ranks : ∀ j, Depth.RankAtLeast (Depth.residual B G base j) k)
    (raw : Repetition.Cut.DT I) (size : raw.leaves ≤ s) (correct : raw.run = f) :
    ∀ j, ∃ v, Depth.exclusive B j v ∧ ∃ R : Finset (Fin m),
      m ≤ R.card * 2^(strength b Δ+1) ∧ ∀ a ∈ R,
      ∃ F, run V f v (T a) order = some F ∧ Exposes f (G j) (B j) F := by
  have computes (x : Input I) : raw.run x = H (fun i => G i x) :=
    (congrFun correct x).trans (r.comp x)
  obtain ⟨u, _, eq, depth⟩ := Depth.raw_depth (B := B) (G := G) r.uses
    width base hk ranks raw size computes
  have c := (cert_run u).weaken depth
  rw [eq, correct] at c
  exact fun j => sample.frequent r (used j) c all width (few j)

end Direct.Section.Edge
