import Direct.CutStop

/-! Hybrid replacements on two independent uniform words and disagreement counts. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I] [Fintype I]

def mixer (S : Finset I) (x y : Word I) : Word I :=
  fun i => if i ∈ S then y i else x i

def exchange (S : Finset I) (p : Word I × Word I) : Word I × Word I :=
  (mixer S p.1 p.2, mixer S p.2 p.1)

omit [Fintype I] in
theorem twice_swap (S : Finset I) : Function.Involutive (exchange S) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [exchange,mixer,h]

def pairs (p : Word I → Word I → Prop) :=
  (univ.filter (fun v : Word I × Word I => p v.1 v.2)).card

def space (I : Type) [Fintype I] [DecidableEq I] := Fintype.card (Word I)

theorem full_size : mass (Set.univ : Set (Word I)) = space I := by
  simp [mass,points,space]

theorem mixer_count (S : Finset I) (C : Set (Word I)) :
    pairs (fun x y => mixer S x y ∈ C) = space I * mass C := by
  let Q := points C ×ˢ (univ : Finset (Word I))
  have size : Q.card = space I * mass C := by
    rw [Nat.mul_comm]
    exact (card_product ..).trans (by rw [card_univ]; rfl)
  rw [← size]
  unfold pairs
  refine card_bij' (fun p _ => exchange S p) (fun p _ => exchange S p)
    ?_ ?_ (fun p _ => twice_swap S p) (fun p _ => twice_swap S p)
  · intro p h
    exact mem_product.mpr ⟨in_points.mpr (mem_filter.mp h).2,mem_univ _⟩
  · intro p h
    have u := in_points.mp (mem_product.mp h).1
    have z : (exchange S (exchange S p)).1 ∈ C := by rw [twice_swap S]; exact u
    exact mem_filter.mpr ⟨mem_univ _,z⟩

theorem pairs_cover {P Q R : Word I → Word I → Prop}
    (h : ∀ x y, P x y → Q x y ∨ R x y) :
    pairs P ≤ pairs Q + pairs R := by
  unfold pairs
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p m
  simp only [mem_filter,mem_univ,true_and,mem_union] at m ⊢
  exact h _ _ m

def switched (f : Word I → Bool) (i : I) : Set (Word I) :=
  {x | f x ≠ f (Function.update x i (!(x i)))}

def changes (f : Word I → Bool) (S : Finset I) :=
  pairs (fun x y => f x ≠ f (mixer S x y))

omit [Fintype I] in
theorem extra (S : Finset I) (x y : Word I) (i : I) :
    mixer (insert i S) x y = Function.update (mixer S x y) i (y i) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [mixer]
  · simp [mixer,e,Function.update_of_ne]

omit [Fintype I] in
theorem flip_witness (f : Word I → Bool) (x : Word I) (i : I) (b : Bool)
    (e : f x ≠ f (Function.update x i b)) : x ∈ switched f i := by
  by_cases a : x i = b
  · rw [← a,Function.update_eq_self] at e
    contradiction
  · have k : b = (!(x i)) := by cases b <;> cases z : x i <;> simp_all
    rw [k] at e
    exact e

theorem single_change (f : Word I → Bool) (S : Finset I) (i : I) :
    changes f (insert i S) ≤ changes f S + space I * mass (switched f i) := by
  rw [← mixer_count S]
  apply pairs_cover
  intro x y h
  by_cases e : f x = f (mixer S x y)
  · right
    rw [extra,e] at h
    exact flip_witness _ _ _ _ h
  · exact Or.inl e

theorem hybrid (f : Word I → Bool) (S : Finset I) :
    changes f S ≤ space I * ∑ i ∈ S, mass (switched f i) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : ∀ x y : Word I, mixer ∅ x y = x := by intros; funext; simp [mixer]
    simp [changes,pairs,e]
  | @insert a S m ih =>
    rw [sum_insert m, Nat.mul_add,Nat.add_comm]
    exact (single_change f S a).trans (Nat.add_le_add_right ih _)

end Direct.Cut
