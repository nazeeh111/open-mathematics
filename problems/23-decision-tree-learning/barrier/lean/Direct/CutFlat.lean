import Direct.CutCount

/-! Uniform counts on faces, including the mass of each free answer. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Cut
open Direct.Budget
set_option maxHeartbeats 700000

variable {I : Type} [DecidableEq I]

def flat (S : Finset I) (C : Set (Word I)) :=
  ∀ x ∈ C, ∀ i ∈ S, ∀ b, Function.update x i b ∈ C

variable {S : Finset I} {C : Set (Word I)} {i : I} {b : Bool}

theorem top_flat : flat S Set.univ := fun _ _ _ _ _ => Set.mem_univ _

theorem stays_flat (h : flat S C) : flat (S.erase i) (face C i b) := by
  rintro x ⟨hx,e⟩ j mj c
  obtain ⟨u,m⟩ := mem_erase.mp mj
  exact ⟨h x hx j m c, by rw [Function.update_of_ne (Ne.symm u),e]⟩

theorem swap_face (h : flat S C) (m : i ∈ S) {x : Word I}
    (hx : x ∈ C) (v : Bool) : Function.update x i v ∈ face C i v :=
  ⟨h x hx i m v, Function.update_self ..⟩

theorem reset {x : Word I} (hx : x ∈ face C i b) (v : Bool) :
    Function.update (Function.update x i v) i b = x := by
  rw [Function.update_idem, ← hx.2, Function.update_eq_self]

variable [Fintype I]

def points (A : Set (Word I)) : Finset (Word I) := univ.filter (· ∈ A)

@[simp]
theorem in_points {x : Word I} : x ∈ points C ↔ x ∈ C := by simp [points]

def mass (A : Set (Word I)) := (points A).card

theorem mass_le {A B : Set (Word I)} (h : A ⊆ B) : mass A ≤ mass B :=
  card_le_card fun _ m => in_points.mpr (h (in_points.mp m))

theorem cover_mass {A B E : Set (Word I)} (h : A ⊆ B ∪ E) :
    mass A ≤ mass B + mass E := by
  apply le_trans _ (card_union_le (points B) (points E))
  apply card_le_card
  intro x m
  exact mem_union.mpr ((h (in_points.mp m)).imp in_points.mpr in_points.mpr)

theorem partition (C : Set (Word I)) (i : I) (b : Bool) :
    mass (face C i b) + mass (face C i (!b)) = mass C := by
  have sep : Disjoint (points (face C i b)) (points (face C i (!b))) := by
    apply disjoint_left.mpr
    intro x u v
    have k := (in_points.mp u).2.symm.trans (in_points.mp v).2
    cases b <;> contradiction
  have eq : points (face C i b) ∪ points (face C i (!b)) = points C := by
    ext x
    simp only [mem_union,in_points]
    cases b <;> cases e : x i <;> simp [face,e]
  unfold mass
  rw [← card_union_of_disjoint sep,eq]

theorem equally (h : flat S C) (m : i ∈ S) (u v : Bool) :
    mass (face C i u) = mass (face C i v) := by
  unfold mass
  refine card_bij' (fun x _ => Function.update x i v)
    (fun x _ => Function.update x i u) ?_ ?_ ?_ ?_
  · exact fun _ e => in_points.mpr (swap_face h m (in_points.mp e).1 v)
  · exact fun _ e => in_points.mpr (swap_face h m (in_points.mp e).1 u)
  · exact fun _ e => reset (in_points.mp e) v
  · exact fun _ e => reset (in_points.mp e) u

theorem twice (h : flat S C) (m : i ∈ S) (v : Bool) :
    2 * mass (face C i v) = mass C := by
  have e := partition C i v
  rw [equally h m (!v) v] at e
  exact (two_mul _).trans e

end Direct.Cut
