import Direct.BandPolynomial

/-! Disjoint products and an exclusion criterion for tests in the lower-degree part. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I K : Type} [Field K] [DecidableEq I] {S T U V : Finset I}
  {f g h : Map I K} {i : I} {d : ℕ}

omit [DecidableEq I] in
theorem cf_add (f g : Map I K) (S : Finset I) :
    cf (fun Y => f Y + g Y) S = cf f S + cf g S := by
  simp [cf,mul_add,sum_add_distrib]

omit [DecidableEq I] in
theorem cf_sub (f g : Map I K) (S : Finset I) :
    cf (fun Y => f Y - g Y) S = cf f S - cf g S := by
  simp [cf,mul_sub,sum_sub_distrib]

omit [DecidableEq I] in
theorem cf_eq (e : ∀ Y ⊆ S, f Y = g Y) : cf f S = cf g S := by
  apply sum_congr rfl
  intro Y hY
  rw [e _ (mem_powerset.mp hY)]

/-- Disjointness is needed only on the subcube used by the coefficient. -/
theorem factor (a : Disjoint S T)
    (eq : ∀ X ⊆ S, ∀ Y ⊆ T, h (X ∪ Y) = f X * g Y) :
    cf h (S ∪ T) = cf f S * cf g T := by
  induction S using Finset.induction_on generalizing f h with
  | empty =>
    rw [empty_union,show cf f ∅ = f ∅ by simp [cf]]
    unfold cf
    rw [mul_sum]
    apply sum_congr rfl
    intro Y hY
    have e := eq ∅ (empty_subset _) Y (mem_powerset.mp hY)
    rw [empty_union] at e
    rw [e]
    ring
  | @insert i S hi ih =>
    have iT : i ∉ T := disjoint_left.mp a (mem_insert_self i S)
    have iU : i ∉ S ∪ T := by simp [hi,iT]
    have d : Disjoint S T := Disjoint.mono_left (subset_insert _ _) a
    have l := ih (f := f) (h := h) d (fun X hx => eq _ (hx.trans (subset_insert _ _)))
    have u := ih (f := pin f i true) (h := pin h i true) d
      (fun X hx Y hy => by
        simpa [pin,setBit,insert_union] using eq (insert i X) (insert_subset_insert i hx) Y hy)
    rw [insert_union,link h iU,link f hi,u,l,sub_mul]

/-- A function depending on a known set of coordinates. -/
def OnSet (f : Map I K) (U : Finset I) :=
  ∀ X Y, (∀ i ∈ U, i ∈ X ↔ i ∈ Y) → f X = f Y

omit [Field K] in
theorem OnSet.strip (e : OnSet f U) (d : Disjoint U T) (X : Finset I)
    {Y : Finset I} (h : Y ⊆ T) : f (X ∪ Y) = f X := by
  apply e
  intro i hi
  have a : i ∉ Y := fun z => disjoint_left.mp d hi (h z)
  simp [a]

theorem OnSet.missing (e : OnSet f U) (a : i ∉ U) (b : i ∈ S) :
    cf f S = 0 := by
  have eq : f = pin f i false := by
    funext X
    apply e
    intro j hj
    have ne : j ≠ i := fun v => a (v ▸ hj)
    simp [setBit,ne]
  rw [eq]
  exact pin_in _ b

theorem pair_product (x : OnSet f U) (y : OnSet g V) (a : S ⊆ U)
    (b : T ⊆ V) (d : Disjoint U V) :
    cf (fun X => f X * g X) (S ∪ T) = cf f S * cf g T := by
  apply factor (d.mono a b)
  intro X hx Y hy
  rw [x.strip d X (hy.trans b),union_comm,y.strip d.symm Y (hx.trans a)]

/-- A nonzero lower witness rules out a coordinate on a lower-degree
part of the formula, even when the large monomial appears only after
additional restrictions. -/
theorem not_legal {H : ℕ} (e : OnSet f U) (a : i ∉ U) (b : Below (d+1) g)
    (up : ¬ Below (H*d+1) (fun X => f X + g X)) :
    ¬ Legal H (fun X => f X + g X) i := by
  rintro ⟨S,hi,nz,s⟩
  rw [cf_add,e.missing a hi,zero_add] at nz
  have t : S.card ≤ d := le_of_not_gt fun v => nz (b _ v)
  apply up
  intro T hT
  exact Classical.byContradiction fun z =>
    (not_le.mpr hT) ((s _ z).trans (Nat.mul_le_mul_left _ t))

theorem threshold_word
    (test : ∀ X ⊆ S, f X = if S ⊆ X then 1 else 0) : cf f S = 1 := by
  unfold cf
  rw [sum_eq_single S]
  · simp [test S (Subset.refl _)]
  · intro X hx ne
    have a := mem_powerset.mp hx
    have b : ¬ S ⊆ X := fun p => ne (Subset.antisymm a p)
    simp [test X a,b]
  simp

end Direct.Band
