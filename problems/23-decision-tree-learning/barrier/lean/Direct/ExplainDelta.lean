import Direct.ExplainFill

/-! The evaluation derivative and its nonvanishing on translated subcubes. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

variable {I K : Type} [DecidableEq I] [Field K]

/-- Alternating sum over the 2^|S| fillings, computed from evaluations. -/
def delta (S : Finset I) (f : Map I K) : Map I K :=
  fun X => cf (fun A => f ((X \ S) ∪ A)) S

/-- One more external pin commutes with the difference. -/
theorem delta_pin (f : Map I K) {S : Finset I} {i : I} (hi : i ∉ S) :
    pin (delta S f) i true = delta S (pin f i true) := by
  funext X
  have eq : (insert i X) \ S = insert i (X \ S) := by
    ext j
    by_cases h : j = i
    · simp [h,hi]
    simp [h]
  simp only [pin,delta,setBit,if_true,eq,insert_union]

/-- The coefficient at R after differencing S is the coefficient
at R union S before differencing, when the sets are disjoint. -/
theorem delta_cf (f : Map I K) {S R : Finset I} (ds : Disjoint R S) :
    cf (delta S f) R = cf f (R ∪ S) := by
  induction R using Finset.induction_on generalizing f with
  | empty =>
    rw [empty_union]
    change (∑ X ∈ (∅ : Finset I).powerset, (-1:K)^((∅ : Finset I).card-X.card) *
      delta S f X) = _
    simp [delta]
  | @insert i R hi ih =>
    have off : i ∉ S := fun h => disjoint_left.mp ds (mem_insert_self _ _) h
    have sub : Disjoint R S := disjoint_left.mpr fun _ a b =>
      disjoint_left.mp ds (mem_insert_of_mem a) b
    have no : i ∉ R ∪ S := by simp [hi,off]
    rw [link _ hi,delta_pin f off,ih _ sub,ih _ sub,insert_union,link _ no]

theorem delta_free (f : Map I K) {S U : Finset I} (sub : S ⊆ U)
    (ok : maximal f U) : extendsOn (U \ S) (delta S f) := by
  intro X
  let Y := X \ U
  let g : Map I K := fun A => f (Y ∪ A)
  have eq : cf g U = cf f U := shift f Y (disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp k).2 h) ok.2
  have seen : cf (delta S g) (U \ S) ≠ 0 := by
    have dis : Disjoint (U \ S) S := disjoint_left.mpr fun _ h k =>
      (mem_sdiff.mp h).2 k
    rw [delta_cf g dis,sdiff_union_of_subset sub,eq]
    exact ok.1
  obtain ⟨A,ha,alive⟩ : ∃ A ∈ (U \ S).powerset, delta S g A ≠ 0 := by
    by_contra! z
    exact seen (sum_eq_zero fun B hb => by simp only [z B hb,mul_zero])
  refine ⟨(X \ (U \ S)) ∪ A,?_,?_⟩
  · intro i hi
    have no : i ∉ A := fun e => hi (mem_powerset.mp ha e)
    simp [hi,no]
  have key : ((X \ (U \ S)) ∪ A) \ S = Y ∪ (A \ S) := by
    ext i
    by_cases hi : i ∈ S
    · simp [hi,Y,sub hi]
    simp [Y,hi]
  simpa only [delta,g,key,union_assoc] using alive

end Direct.Explain
