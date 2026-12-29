import Direct.CutBarrier

/-! Sizes and refinements of subcubes on a finite Boolean cube. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I] [Fintype I]
  {C : Set (Word I)} {P Q G S : Finset I} {y z : Word I}

abbrev box (P : Finset I) (x : Word I) := fixOn Set.univ P x

omit [DecidableEq I] [Fintype I] in
theorem member {x : Word I} : x ∈ box P y ↔ ∀ j ∈ P, x j = y j :=
  ⟨fun h => h.2, fun h => ⟨Set.mem_univ _,h⟩⟩

theorem flat_box (P : Finset I) (y : Word I) : flat (univ \ P) (box P y) := by
  intro x h i m b
  apply member.mpr
  intro j n
  have a : j ≠ i := by rintro rfl; exact (mem_sdiff.mp m).2 n
  rw [Function.update_of_ne a,member.mp h j n]

omit [Fintype I] in
theorem face_box (P : Finset I) (y : Word I) (i : I) :
    face (box P y) i (y i) = box (insert i P) y := by
  ext x
  constructor
  · rintro ⟨h,e⟩
    exact member.mpr (fun j m => by
      rcases mem_insert.mp m with rfl|m
      · exact e
      · exact member.mp h j m)
  · intro h
    exact ⟨member.mpr fun j m => member.mp h j (mem_insert_of_mem m),
      member.mp h i (mem_insert_self ..)⟩

theorem cube_size (P : Finset I) (x : Word I) :
    2^P.card * mass (box P x) = space I := by
  induction P using Finset.induction_on with
  | empty => simp [box,full_size]
  | @insert i P h ih =>
    have m : i ∈ univ \ P := mem_sdiff.mpr ⟨mem_univ _,h⟩
    rw [card_insert_of_not_mem h,pow_succ,Nat.mul_assoc,← face_box,
        twice (flat_box P x) m,ih]

omit [Fintype I] in
theorem together (h : ∀ i ∈ Q, i ∉ P) :
    fixOn (box P y) Q z = box (P ∪ Q) (mixer Q y z) := by
  ext x
  rw [member]
  constructor
  · rintro ⟨u,v⟩ j m
    by_cases n : j ∈ Q
    · simpa [mixer,n] using v j n
    · simpa [mixer,n] using member.mp u j ((mem_union.mp m).resolve_right n)
  · intro u
    constructor
    · refine member.mpr (fun j m => ?_)
      have n : j ∉ Q := fun a => h j a m
      simpa [mixer,n] using u j (mem_union_left _ m)
    · exact fun j m => by simpa [mixer,m] using u j (mem_union_right _ m)

theorem cube_error {f : Word I → Bool} {b : Bool} {m : ℕ}
    (h : box P y ⊆ {x ∈ C | f x ≠ b}) (small : P.card ≤ m) :
    space I ≤ 2^m * err f (fun _ => b) C := by
  rw [← cube_size P y]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small) (mass_le h)

omit [Fintype I] in
theorem full_part {k : ℕ} (p : Q ⊆ S) (count : (Q \ G).card ≤ k) :
    Q.card ≤ k + (S ∩ G).card := by
  have cap := card_le_card (show Q ∩ G ⊆ S ∩ G from inter_subset_inter p Subset.rfl)
  have e := card_sdiff_add_card_inter Q G
  omega

end Direct.Cut
