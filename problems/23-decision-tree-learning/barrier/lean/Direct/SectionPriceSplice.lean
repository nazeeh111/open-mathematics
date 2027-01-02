import Direct.SectionPriceTrials
import Direct.SectionSpliceRecovery

/-!
# Pricing the retained factors of a splice partition

`unions` lists the candidate coordinate sets. One satisfying word can serve
all candidates. In its absence, `trials` lists every overwrite on each
candidate. Both conclusions use the density of the original event.
-/

open Finset UniformBarrier Direct.Section.Splice
namespace Direct.Section.Price

variable {I : Type} [DecidableEq I] {J S : Finset (Finset I)} {b p q : ℕ}

/-- Candidate supports with repeated unions removed. -/
def unions (J : Finset (Finset I)) (b : ℕ) :=
  (small J card b).image fun S => S.biUnion id

theorem union_mem (disj : (J : Set (Finset I)).PairwiseDisjoint id)
    (sub : S ⊆ J) (size : (S.biUnion id).card ≤ b) :
    S.biUnion id ∈ unions J b := by
  refine mem_image.mpr ⟨S, mem_small.mpr ⟨sub, ?_⟩, rfl⟩
  rw [card_biUnion (disj.subset (show (S : Set (Finset I)) ⊆ J from sub))] at size
  exact size

variable [Fintype I] {P : I → Finset I} {E A : Event I} {w : Input I}
    {K : Input I → Prop} {C D : Finset I}

/-- The empirical numerator when every Boolean word occurs once. -/
def solutions (E : Event I) : Finset (Input I) := univ.filter fun x => E x = true

theorem mem_solutions : w ∈ solutions E ↔ E w = true := by
  simp only [solutions, mem_filter, mem_univ, true_and]

theorem retained_miss (hC : C ∈ retained E P) :
    ∃ u, u ∉ projection (solutions E) C := by
  obtain ⟨x, hx⟩ := (mem_retained.mp hC).2
  refine ⟨fun i => x i, fun mem => ?_⟩
  obtain ⟨y, hy, agrees⟩ := mem_projection.mp mem
  exact hx ⟨y, mem_solutions.mp hy, fun i hi => agrees ⟨i, hi⟩⟩

theorem retained_bound (fac : Factors E P)
    (dense : p * 2 ^ Fintype.card I ≤ q * (solutions E).card) (b : ℕ) :
    (small (retained E P) card b).card * p ≤ 2 ^ b * q :=
  small_bound fac.disjoint (fun _ h => retained_miss h) dense b

theorem unions_bound (fac : Factors E P)
    (dense : p * 2 ^ Fintype.card I ≤ q * (solutions E).card) (b : ℕ) :
    (unions (retained E P) b).card * p ≤ 2 ^ b * q :=
  (Nat.mul_le_mul_right p card_image_le).trans (retained_bound fac dense b)

theorem retained_trials_bound (fac : Factors E P)
    (dense : p * 2 ^ Fintype.card I ≤ q * (solutions E).card) (b : ℕ) :
    (trials (retained E P) b).card * p ≤ 2 ^ (b + b) * q :=
  trials_bound fac.disjoint (fun _ h => retained_miss h) dense b

/-- The same listed support works for every satisfying word. -/
theorem unions_recover (fac : Factors E P) (split : Split E D A K) (size : D.card ≤ b) :
    ∃ U ∈ unions (retained E P) b, U ⊆ D ∧
      ∀ w, E w = true → ∀ x, E (splice U w x) = true ↔ K x := by
  obtain ⟨S, sub, inside, recovers⟩ := fac.recover split
  exact ⟨_, union_mem fac.disjoint sub ((card_le_card inside).trans size), inside, recovers⟩

/-- A positive density lower bound supplies the witness used in the proof.
The enumerated trials themselves do not require a witness as input. -/
theorem trials_recover (fac : Factors E P) (split : Split E D A K) (size : D.card ≤ b)
    (positive : 0 < p) (dense : p * 2 ^ Fintype.card I ≤ q * (solutions E).card) :
    ∃ t ∈ trials (retained E P) b, ∀ x, E (Price.overwrite t x) = true ↔ K x := by
  have pos : 0 < (solutions E).card := by
    by_contra bad
    rw [Nat.eq_zero_of_not_pos bad, mul_zero] at dense
    exact Nat.not_le_of_lt (Nat.mul_pos positive (Nat.pow_pos (by decide))) dense
  obtain ⟨w, hw⟩ := card_pos.mp pos
  obtain ⟨S, sub, inside, recovers⟩ := fac.recover split
  obtain ⟨t, ht, eq⟩ := can_overwrite fac.disjoint sub ((card_le_card inside).trans size) w
  refine ⟨t, ht, fun x => ?_⟩
  have same : Price.overwrite t x = splice (S.biUnion id) w x := funext (eq x)
  rw [same]
  exact recovers w (mem_solutions.mp hw) x

end Direct.Section.Price
