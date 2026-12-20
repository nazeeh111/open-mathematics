import Direct.ExplainDelta

/-! Difference update and a nonconstant highest coefficient in a slice. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

variable {I J K : Type} [DecidableEq I] [Field K]

def diff (p : Finset I → Finset J → K) (S : Finset I) (Z : Finset J) :=
  delta S (fun X => p X Z)

variable {S U : Finset I} {p : Finset I → Finset J → K} {i : I}

theorem diff_in (hi : i ∈ S) (X : Finset I) (Z : Finset J) :
    diff p S Z (insert i X) = diff p S Z X := by
  have e : insert i X \ S = X \ S := by
    ext j
    by_cases h : j = i <;> simp [h,hi]
  simp only [diff,delta,e]

theorem diff_next (hi : i ∉ S) {X : Finset I} (hx : i ∉ X) (Z : Finset J) :
    diff p (insert i S) Z X = diff p S Z (insert i X) - diff p S Z X := by
  have e : X \ insert i S = X \ S := by
    ext j
    by_cases h : j = i <;> simp [h,hx]
  have h : insert i X \ S = insert i (X \ S) := by
    ext j
    by_cases hs : j = i <;> simp [hs,hi]
  unfold diff delta
  rw [e,h,link _ hi]
  unfold pin
  simp only [setBit,if_true,insert_union,union_insert]

theorem diff_top {f : Map I K} (sub : S ⊆ U) (ok : maximal f U) :
    maximal (delta S f) (U \ S) := by
  have dis : Disjoint (U \ S) S := disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp h).2 k
  constructor
  · rw [delta_cf f dis,sdiff_union_of_subset sub]
    exact ok.1
  intro V strict
  by_cases h : Disjoint V S
  · rw [delta_cf f h]
    apply ok.2
    constructor
    · have e := union_subset_union strict.1 (Subset.rfl : S ⊆ S)
      rwa [sdiff_union_of_subset sub] at e
    intro he
    apply strict.2
    intro i hi
    exact mem_sdiff.mpr ⟨he (mem_union_left _ hi),fun k => disjoint_left.mp h hi k⟩
  obtain ⟨i,hi,hS⟩ := not_disjoint_iff.mp h
  have eq : pin (delta S f) i true = delta S f := by
    funext X
    exact diff_in (p := fun A (_ : Finset Unit) => f A) hS X ∅
  have hz := pin_in (f := delta S f) true hi
  rwa [eq] at hz

omit [DecidableEq I] in
theorem minus_maximal {f : Map I K} (ok : maximal f U) (ne : 0 < U.card) (v : K) :
    maximal (fun X => f X - v) U := by
  have eq (V : Finset I) (pos : 0 < V.card) :
      cf (fun X => f X - v) V = cf f V := by
    have z : cf (fun _ : Finset I => v) V = 0 := constant_below v (by decide : 0 < 1) V pos
    have h : cf (fun X => f X - v) V = cf f V - cf (fun _ => v) V := by
      simp only [cf,mul_sub,sum_sub_distrib]
    rw [h,z,sub_zero]
  exact ⟨by rw [eq _ ne]; exact ok.1,fun V h =>
    (eq V (lt_trans ne (card_lt_card h))).trans (ok.2 V h)⟩

end Direct.Explain
