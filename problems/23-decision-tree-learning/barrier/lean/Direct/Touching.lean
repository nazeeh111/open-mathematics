import Barrier.Cube

/-!
Impure cubes may overlap arbitrarily. Each point in one such cube
is charged to a nearest positive point in the cube. The total charge
can be bounded by the sensitive coordinates of the positive points,
with no dependence on the number of cubes through a point.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Normal
variable {I : Type} [DecidableEq I] [Fintype I]

def sensitive (f : Input I → Bool) (y : Input I) :=
  univ.filter fun i => f (Function.update y i (!y i)) ≠ f y

def gap (x y : Input I) := univ.filter fun i => y i ≠ x i

def touches (f : Input I → Bool) (E : Finset (Input I)) (x : Input I) :=
  ∃ S : Finset I, (∃ y, Agrees S y x ∧ f y = true) ∧
    ∀ y, Agrees S y x → f y = true → y ∈ E

def neighborhood (f : Input I → Bool) (y : Input I) :=
  univ.filter fun x => gap x y ⊆ sensitive f y

theorem near {f : Input I → Bool} {E : Finset (Input I)} {x : Input I}
    (hit : touches f E x) :
    ∃ y ∈ E, f y = true ∧ x ∈ neighborhood f y := by
  obtain ⟨S,⟨z,hz,vz⟩,only⟩ := hit
  let P := univ.filter fun y => Agrees S y x ∧ f y = true
  have live : P.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hz,vz⟩⟩
  obtain ⟨y,hy,minimal⟩ := exists_min_image P (fun y => (gap x y).card) live
  obtain ⟨_,same,val⟩ := mem_filter.mp hy
  refine ⟨y,only y same val,val,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro i hi
  have diff := (mem_filter.mp hi).2
  have out : i ∉ S := fun h => diff (same i h)
  let t := Function.update y i (!y i)
  have agrees : Agrees S t x := by
    intro j hj
    have ne : j ≠ i := by rintro rfl; exact out hj
    exact (Function.update_of_ne ne _ _).trans (same j hj)
  have eq : t i = x i := by
    have e : (!y i) = x i := (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ diff
    exact (Function.update_self _ _ _).trans e
  have sub : gap x t ⊆ gap x y := by
    intro j hj
    have hne := (mem_filter.mp hj).2
    by_cases n : j = i
    · subst j; exact False.elim (hne eq)
    exact mem_filter.mpr ⟨mem_univ _,by simpa [t,Function.update_of_ne n] using hne⟩
  have strict : gap x t ⊂ gap x y :=
    ⟨sub,fun reverse => (mem_filter.mp (reverse hi)).2 eq⟩
  refine mem_filter.mpr ⟨mem_univ _,fun samef => ?_⟩
  have better := minimal t (mem_filter.mpr ⟨mem_univ _,agrees,samef.trans val⟩)
  exact (not_le_of_gt (card_lt_card strict)) better

theorem volume (f : Input I → Bool) (y : Input I) :
    (neighborhood f y).card ≤ 2^(sensitive f y).card := by
  let B := neighborhood f y
  let S := sensitive f y
  let g := fun x : B => fun i : S => x.val i.val
  have same : ∀ x : B, ∀ i ∉ S, x.val i = y i := by
    intro x i out
    by_contra ne
    exact out ((mem_filter.mp x.property).2 (mem_filter.mpr ⟨mem_univ _,Ne.symm ne⟩))
  have inj : Function.Injective g := by
    intro x z e
    apply Subtype.ext
    funext i
    by_cases h : i ∈ S
    · exact congrFun e ⟨i,h⟩
    exact (same x i h).trans (same z i h).symm
  simpa [B,S,Fintype.card_fun] using Fintype.card_le_of_injective g inj

/-- Weighted deletion bound. Count each erroneous positive point once. -/
theorem overlap (f : Input I → Bool) (E : Finset (Input I)) :
    (univ.filter (touches f E)).card ≤
      ∑ y ∈ E.filter (fun y => f y = true), 2^(sensitive f y).card := by
  let V := E.filter fun y => f y = true
  have sub : univ.filter (touches f E) ⊆ V.biUnion (neighborhood f) := by
    intro x hx
    obtain ⟨y,err,v,within⟩ := near (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨err,v⟩,within⟩
  exact (card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum (fun y _ => volume f y)))

theorem charge {f : Input I → Bool} {E B : Finset (Input I)} {w : ℕ}
    (paid : ∀ x ∈ B, x ∈ E ∨ touches f E x)
    (cap : ∀ y, f y = true → (sensitive f y).card ≤ w) :
    B.card ≤ E.card * 2^w := by
  let part := fun y => if f y = true then neighborhood f y else {y}
  have sub : B ⊆ E.biUnion part := by
    intro x hx
    rcases paid x hx with err|hit
    · refine mem_biUnion.mpr ⟨x,err,?_⟩
      by_cases h : f x = true <;> simp [part,h,neighborhood,gap]
    obtain ⟨y,err,v,within⟩ := near hit
    exact mem_biUnion.mpr ⟨y,err,by simpa [part,v] using within⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine le_trans ?_ (sum_const_nat (s := E) (f := fun _ => 2^w) (m := 2^w) (by intros; rfl)).le
  apply sum_le_sum
  intro y _
  unfold part
  split
  · next h => exact (volume f y).trans (Nat.pow_le_pow_right (by decide) (cap y h))
  rw [card_singleton]
  exact Nat.pow_pos (by decide)

theorem bound {f : Input I → Bool} {y : Input I} {S : Finset I}
    (fixed : ∀ x, Agrees S x y → f x = f y) : (sensitive f y).card ≤ S.card := by
  apply card_le_card
  intro i hi
  by_contra outside
  apply (mem_filter.mp hi).2
  apply fixed
  intro j hj
  exact Function.update_of_ne (by rintro rfl; exact outside hj) _ _

end Direct.Normal
