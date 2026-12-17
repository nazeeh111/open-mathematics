import Direct.PrimeSupport
import Direct.LearnAccess

/-! Full binary differences force a common point at which the active
terms cover the entire block, even for an arbitrary Boolean readout. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes
open scoped Classical
noncomputable section
namespace Direct.Overlap

set_option maxHeartbeats 1600000

variable {I J : Type} [DecidableEq I]
  {P : J → Finset I} {v : J → Input I} {f g : Fn I}
  {x : Input I} {S B : Finset I} {w t : ℕ}

def active (P : J → Finset I) (v : J → Input I) (C : Finset J) (x : Input I) :=
  C.filter fun j => truth P v j x

def together (P : J → Finset I) (v : J → Input I) (A : Finset J) (x : Input I) :=
  decide (∀ j ∈ A, truth P v j x)

structure Model (w t : ℕ) (P : J → Finset I) (v : J → Input I)
    (C : Finset J) (f : Fn I) : Prop where
  width : ∀ j ∈ C, (P j).card ≤ w
  overlap : ∀ x, (active P v C x).card ≤ t
  readout : ∃ H : Finset J → Bool, ∀ x, f x = H (active P v C x)

theorem xor_delta (B : Finset I) (f g : Fn I) :
    delta B (fun x => f x ^^ g x) = fun x => delta B f x ^^ delta B g x := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [dstep _ hi,ih,dstep f hi,dstep g hi]
    funext x
    exact (show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) by decide)
      (delta B f x) (delta B g x) (delta B f (turn i x)) (delta B g (turn i x))

theorem positive_near (h : delta B f x = true) :
    ∃ y, (∀ i ∉ B, y i = x i) ∧ f y = true := by
  induction B using Finset.induction_on generalizing x with
  | empty =>
    rw [dnil] at h
    exact ⟨x,fun _ _ => rfl,h⟩
  | @insert i B hi ih =>
    rw [dstep _ hi,diff] at h
    by_cases a : delta B f x = true
    · obtain ⟨y,e,b⟩ := ih a
      exact ⟨y,fun j hj => e j (fun u => hj (mem_insert_of_mem u)),b⟩
    have d : delta B f (turn i x) = true := by simpa [a] using h
    obtain ⟨y,e,b⟩ := ih d
    refine ⟨y,fun j hj => ?_,b⟩
    have ne : j ≠ i := fun eq => hj (mem_insert.mpr (Or.inl eq))
    exact (e j (fun u => hj (mem_insert_of_mem u))).trans (if_neg ne)

theorem supported (uses : Uses S f) (h : delta B f x = true) : B ⊆ S := by
  intro i hi
  by_contra outside
  have eq : Agrees S x (turn i x) := by
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [turn,ne]
  have v := (uses.derive (B.erase i)) _ _ eq
  rw [derased f hi,diff,v] at h
  simp at h

theorem witness_product (P : J → Finset I) (v : J → Input I)
    (C A : Finset J) (H : Finset J → Bool)
    (live : delta B (fun y => together P v A y && H (active P v C y)) x = true) :
    ∃ U ⊆ A ∪ C, delta B (together P v U) x = true := by
  induction C using Finset.induction_on generalizing A H with
  | empty =>
    have one : H ∅ = true := by
      obtain ⟨y,_,h⟩ := positive_near live
      simpa [active] using (Bool.and_eq_true _ _ |>.mp h).2
    refine ⟨A,by simp,?_⟩
    simpa [active,one] using live
  | @insert j C hj ih =>
    let F : Finset J → Bool := fun D => H D ^^ H (insert j D)
    have e : (fun y => together P v A y && H (active P v (insert j C) y)) =
        fun y => (together P v A y && H (active P v C y)) ^^
          (together P v (insert j A) y && F (active P v C y)) := by
      funext y
      by_cases h : truth P v j y
      · have on : together P v (insert j A) y = together P v A y := by
          simp [together,forall_mem_insert,h]
        have act : active P v (insert j C) y = insert j (active P v C y) := by
          simp [active,filter_insert,h]
        rw [on,act]
        exact (show ∀ a b c : Bool, (a && c) = ((a && b) ^^ (a && (b ^^ c))) by decide)
          _ (H (active P v C y)) _
      · simp [active,together,filter_insert,forall_mem_insert,h]
    rw [e,xor_delta] at live
    by_cases yes : delta B (fun y => together P v A y && H (active P v C y)) x = true
    · obtain ⟨U,sub,h⟩ := ih A H yes
      exact ⟨U,sub.trans (union_subset_union (Subset.refl _) (subset_insert _ _)),h⟩
    have no : delta B (fun y => together P v (insert j A) y && F (active P v C y)) x = true :=
      by simpa [yes] using live
    obtain ⟨U,sub,h⟩ := ih (insert j A) F no
    refine ⟨U,sub.trans ?_,h⟩
    intro i he
    simp only [mem_insert,mem_union] at he ⊢
    tauto

theorem cover_product (U : Finset J) (h : delta B (together P v U) x = true) :
    B ⊆ U.biUnion P := by
  apply supported _ h
  intro y z eq
  have same (j : J) (hj : j ∈ U) : truth P v j y ↔ truth P v j z := by
    have loc : Agrees (P j) y z := fun i hi => eq i (mem_biUnion.mpr ⟨j,hj,hi⟩)
    exact ⟨fun a i hi => (loc i hi).symm.trans (a i hi),
      fun a i hi => (loc i hi).trans (a i hi)⟩
  have iff : (∀ j ∈ U, truth P v j y) ↔ ∀ j ∈ U, truth P v j z :=
    ⟨fun a j hj => (same j hj).mp (a j hj),fun a j hj => (same j hj).mpr (a j hj)⟩
  simp only [together,iff]

variable {C : Finset J}

theorem Model.realize (h : Model w t P v C f) (live : delta B f x = true) :
    ∃ y, (∀ i ∉ B, y i = x i) ∧ B ⊆ (active P v C y).biUnion P := by
  obtain ⟨H,rep⟩ := h.readout
  have e : (fun y => together P v ∅ y && H (active P v C y)) = f := by
    funext y
    simp [together,rep y]
  rw [← e] at live
  obtain ⟨U,sub,prod⟩ := witness_product P v C ∅ H live
  rw [empty_union] at sub
  obtain ⟨y,off,all⟩ := positive_near prod
  have ok : ∀ j ∈ U, truth P v j y := of_decide_eq_true all
  refine ⟨y,off,(cover_product _ prod).trans ?_⟩
  intro i hi
  obtain ⟨j,hj,r⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨sub hj,ok j hj⟩,r⟩

theorem Model.small [Fintype I] (h : Model w t P v C f) : Low (t*w) f := by
  apply low_of_limit
  rintro B ⟨z,live⟩
  obtain ⟨y,_,sub⟩ := h.realize live
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have b : (∑ j ∈ active P v C y, (P j).card) ≤ ∑ _j ∈ active P v C y, w :=
    sum_le_sum fun j hj => h.width _ (mem_filter.mp hj).1
  rw [sum_const,nsmul_eq_mul] at b
  exact b.trans (Nat.mul_le_mul_right _ (h.overlap y))

end Direct.Overlap
