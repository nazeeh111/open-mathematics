import Direct.AddressEndpoints

/-!
# Passing the unknown representation to either child
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

def pins (i : I) (v : Bool) : Finset I := if v then {i} else ∅

def pin (i : I) (v : Bool) (X : Finset I) := X.erase i ∪ pins i v

def restrict (f : Finset I → Prop) (i : I) (v : Bool) := fun X => f (pin i v X)

theorem pin_mono (i : I) (v : Bool) : Monotone (pin i v) :=
  fun _ _ h => union_subset_union (erase_subset_erase _ h) Subset.rfl

theorem restrict_value (f : Finset I → Prop) (i : I) (X : Finset I) :
    restrict f i (decide (i ∈ X)) X ↔ f X := by
  have e : pin i (decide (i ∈ X)) X = X := by
    ext y
    by_cases h : i ∈ X
    · by_cases e : y = i
      · simp [pin,pins,h,e]
      · simp [pin,pins,h,e]
    · by_cases k : y = i
      · simp [pin,pins,k,h]
      · simp [pin,pins,k,h]
  unfold restrict
  rw [e]

theorem restrict_support (h : Supports f U) (ui : i ∈ U) (v : Bool) :
    Supports (restrict f i v) (U.erase i) := by
  intro X
  have eq : pin i v X ∩ U = pin i v (X ∩ U.erase i) := by
    ext y
    by_cases e : y = i
    · cases v <;> simp [e,pin,pins,ui]
    · cases v <;> simp [e,pin,pins]
  unfold restrict
  exact (h _).trans (by rw [eq])

theorem pin_sub (v : Bool) (ic : i ∈ C) (sub : P ⊆ C.erase i) : pin i v P ⊆ C := by
  apply union_subset
  · exact (erase_subset _ _).trans (sub.trans (erase_subset _ _))
  · cases v <;> simp [pins,ic]

theorem outside_pin (h : Disjoint X (C.erase i)) : Disjoint (X.erase i) C := by
  apply disjoint_left.mpr
  intro z hz zc
  obtain ⟨n,inX⟩ := mem_erase.mp hz
  exact disjoint_left.mp h inX (mem_erase.mpr ⟨n,zc⟩)

theorem pin_join (v : Bool) (i : I) (P X : Finset I) :
    pin i v (P ∪ X) = pin i v P ∪ X.erase i := by
  ext z
  simp only [pin,mem_union,mem_erase]; tauto

theorem restrict_flat (h : Flat f C) (ic : i ∈ C) (v : Bool) :
    Flat (restrict f i v) (C.erase i) := by
  intro A B ab bc
  rcases h _ _ (pin_mono i v ab) (pin_sub v ic bc) with x|z|eq
  · exact .inl x
  · apply Or.inr; apply Or.inl
    intro V outside
    unfold restrict
    rw [pin_join]
    exact z _ (outside_pin outside)
  · apply Or.inr; apply Or.inr
    intro V outside
    unfold restrict
    rw [pin_join,pin_join]
    exact eq _ (outside_pin outside)

theorem restrict_width {w : ℕ} (h : Width f C w) (ic : i ∈ C) (v : Bool) :
    Width (restrict f i v) (C.erase i) w := by
  intro A a
  obtain ⟨S,d,k,uses⟩ := h _ (pin_sub v ic a)
  refine ⟨S,Disjoint.mono_right (erase_subset _ _) d,k,?_⟩
  intro Y outside
  have eq : (Y ∩ S).erase i = Y.erase i ∩ S := by
    ext z; simp
  unfold restrict
  rw [pin_join,pin_join,eq]
  exact uses _ (outside_pin outside)

theorem Addressed.step {b w : ℕ} (h : Addressed f U C (b+1) w)
    (ic : i ∈ C) (v : Bool) : Addressed (restrict f i v) (U.erase i) (C.erase i) b w := by
  refine ⟨h.inc.comp (pin_mono i v),restrict_support h.used (h.sub ic) v,
    erase_subset_erase _ h.sub,?_,restrict_flat h.flat ic v,restrict_width h.width ic v⟩
  have le := h.count
  have lt := card_erase_lt_of_mem ic
  omega

end Direct.Address
