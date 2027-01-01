import Direct.RepeatUnateResult

/-!
# Computable statistics for choosing a tree

The problem consists of the labeled sample, the cutoffs, the threshold
and a list of coordinates to scan. Its data do not include the target
function or the orientation of any coordinate. The explicit finite tests
below compute the statistics and split predicate used by the accuracy proof.
-/

open Finset UniformBarrier
namespace Direct.Repetition.Optimize
open Cut

structure Problem (I J : Type) where
  words : J → Input I
  labels : J → Bool
  D : ℕ
  m : ℕ
  rate : ℚ
  axes : List I
  covers : ∀ i, i ∈ axes

variable {I J : Type}

/-- With an ordered coordinate type the order of the scan is canonical. -/
def problem [LinearOrder I] [Fintype I] (Q : J → Input I) (label : J → Bool)
    (D m : ℕ) (τ : ℚ) : Problem I J :=
  ⟨Q, label, D, m, τ, univ.sort (· ≤ ·), fun _ => (mem_sort _).mpr (mem_univ _)⟩

variable [Fintype J] (P : Problem I J)

/-- A bounded universal quantifier over the pins decides which words enter
the numerator. The denominator counts every example, with multiplicity. -/
def estimate (S : Finset I) (a : Input I) (i : I) : ℚ :=
  |(∑ j, if ∀ k ∈ S, P.words j k = a k then Unate.signed (P.words j i) (P.labels j)
    else 0) / (Fintype.card J : ℚ)|

theorem estimate_eq (S : Finset I) (a : Input I) (i : I) :
    estimate P S a i = Unate.empirical P.words P.labels S a i := by
  unfold estimate Unate.empirical Unate.signedMoment
  apply congrArg (fun z : ℚ => |z / (Fintype.card J : ℚ)|)
  refine sum_congr rfl fun j _ => ?_
  by_cases fit : Agrees S (P.words j) a
  · rw [if_pos fit]
    unfold Agrees at fit
    rw [if_pos fit]
  rw [if_neg fit]
  unfold Agrees at fit
  rw [if_neg fit]

variable [Fintype I]

def positives (F : Face I) : ℚ :=
  ((univ.filter fun j => (∀ i b, F i = some b → P.words j i = b) ∧
    P.labels j = true).card : ℚ) / Fintype.card J

theorem positives_eq (F : Face I) :
    positives P F = Unate.labelMass P.words P.labels F := by
  unfold positives Unate.labelMass
  apply congrArg (fun S : Finset J => (S.card : ℚ) / Fintype.card J)
  ext j
  simp only [mem_filter, Fits]

def price (F : Face I) (b : Bool) : ℚ :=
  let p := Unate.clip (2^Prune.width F * positives P F)
  if b then 1 - p else p

theorem price_eq (F : Face I) (b : Bool) :
    price P F b = Unate.leafScore P.words P.labels F b := by
  rw [price, positives_eq]
  rfl

/-- Mathematical admission criterion, used only in the specification. -/
abbrev Allowed : Face I → I → Prop :=
  Unate.Available (Unate.empirical P.words P.labels) P.D P.m P.rate

theorem free_of_allowed {F : Face I} {i : I} (h : Allowed P F i) : F i = none := by
  by_contra used
  exact h.free (mem_filter.mpr ⟨mem_univ _, used⟩)

variable [DecidableEq I]

def passes (F : Face I) (i : I) : Bool :=
  let S := Prune.pins F
  let a := Unate.pattern F
  let p := estimate P S a i
  decide (S.card < P.D ∧ i ∉ S ∧
    3 * P.rate / 4 ≤ Unate.clip (2^S.card * p) ∧
    (P.m < P.D → estimate P ∅ a i / 2^(P.m+1) ≤ p))

theorem passes_iff (F : Face I) (i : I) : passes P F i = true ↔ Allowed P F i := by
  simp only [passes, estimate_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨width, fresh, near, far⟩
    exact ⟨width, fresh, near, far⟩
  intro h
  exact ⟨h.width, h.free, h.local_ok, h.global_ok⟩

def tests (F : Face I) : List I := P.axes.filter (passes P F)

theorem mem_tests (F : Face I) (i : I) : i ∈ tests P F ↔ Allowed P F i := by
  rw [tests, List.mem_filter, passes_iff, and_iff_right (P.covers i)]

end Direct.Repetition.Optimize
