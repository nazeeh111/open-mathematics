import Direct.BudgetTree

/-! Injection of affordable supports with a separate accounting for the light slots. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- The test charged for a set is entirely local at one gate. -/
def sets (S : Finset I) (w : I → ℕ) (b : ℕ) :=
  S.powerset.filter (fun Z => (∑ i ∈ Z, w i) ≤ b)

omit [DecidableEq I] in
theorem in_sets {S Z : Finset I} {w : I → ℕ} {b : ℕ} :
    Z ∈ sets S w b ↔ Z ⊆ S ∧ (∑ i ∈ Z, w i) ≤ b := by
  simp [sets]

omit [DecidableEq I] in
theorem send_sets {S : Finset I} {T : Finset J} {b : ℕ}
    {w : I → ℕ} {p : J → ℕ} {e : I → J}
    (inj : Function.Injective e) (inside : ∀ i ∈ S, e i ∈ T)
    (cost : ∀ i ∈ S, p (e i) ≤ 7 * w i) :
    (sets S w b).card ≤ (sets T p (7*b)).card := by
  apply card_le_card_of_injOn (fun Z => Z.image e)
  · intro Z hZ
    obtain ⟨s,a⟩ := in_sets.mp hZ
    apply in_sets.mpr
    constructor
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact inside _ (s hi)
    · rw [sum_image inj.injOn]
      refine le_trans (Finset.sum_le_sum (fun i hi => cost i (s hi))) ?_
      rw [← mul_sum]
      exact Nat.mul_le_mul_left 7 a
  · intro X _ Y _ eq
    exact Finset.image_injective inj eq

omit [DecidableEq I] in
theorem subset_price {S Z : Finset I} {w : I → ℕ} {b : ℕ}
    (pos : ∀ i ∈ S, 0 < w i) (h : Z ∈ sets S w b) : Z.card ≤ b := by
  obtain ⟨s,a⟩ := in_sets.mp h
  have p : ∑ _i ∈ Z, (1:ℕ) ≤ ∑ i ∈ Z, w i := sum_le_sum (fun i hi => pos i (s hi))
  simpa using p.trans a

theorem add_free {S T : Finset I} {w : I → ℕ} {b : ℕ}
    (dis : Disjoint S T) (free : ∀ j ∈ T, w j = 0) :
    (sets S w b).card * 2^T.card ≤ (sets (S ∪ T) w b).card := by
  rw [← card_powerset, ← card_product]
  apply card_le_card_of_injOn (fun z => z.1 ∪ z.2)
  · rintro ⟨X,Y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨s,a⟩ := in_sets.mp hx
    have t := mem_powerset.mp hy
    have ne := Disjoint.mono s t dis
    apply in_sets.mpr
    change (X ∪ Y) ⊆ S ∪ T ∧ (∑ i ∈ X ∪ Y, w i) ≤ b
    refine ⟨union_subset_union s t,?_⟩
    rw [sum_union ne, Finset.sum_eq_zero (s := Y) (fun i hi => free i (t hi)), add_zero]
    exact a
  · rintro ⟨X,Y⟩ h ⟨U,V⟩ g e
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp g
    have s : X ⊆ S := (in_sets.mp hx).1
    have t : Y ⊆ T := mem_powerset.mp hy
    have s' : U ⊆ S := (in_sets.mp hu).1
    have t' : V ⊆ T := mem_powerset.mp hv
    change X ∪ Y = U ∪ V at e
    have h1 (i : I) : i ∈ X ∨ i ∈ Y ↔ i ∈ U ∨ i ∈ V := by
      rw [← mem_union,← mem_union,e]
    apply Prod.ext
    · change X = U
      ext i
      exact ⟨fun hi => ((h1 i).mp (.inl hi)).resolve_right
        (fun z => disjoint_left.mp dis (s hi) (t' z)),
        fun hi => ((h1 i).mpr (.inl hi)).resolve_right
        (fun z => disjoint_left.mp dis (s' hi) (t z))⟩
    · change Y = V
      ext i
      exact ⟨fun hi => ((h1 i).mp (.inr hi)).resolve_left
        (fun z => disjoint_left.mp dis (s' z) (t hi)),
        fun hi => ((h1 i).mpr (.inr hi)).resolve_left
        (fun z => disjoint_left.mp dis (s z) (t' hi))⟩

end Direct.Budget
