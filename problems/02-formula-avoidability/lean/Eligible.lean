import Fast

/-!
A shape can be skipped if a required domain is empty. Enumerate viable
choices once per variable and take their product before filling slots.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

def choices (d : Domain) (bit : Nat) : List Nat :=
  let rest := if d.first.isEmpty || d.last.isEmpty then [] else [bit]
  if d.frozen.isEmpty then rest else 0 :: rest

def shapes (d : Variable → Domain) : List Nat :=
  (choices (d 0) 1).flatMap fun a =>
  (choices (d 1) 2).flatMap fun b =>
  (choices (d 2) 4).flatMap fun c =>
  (choices (d 3) 8).map fun e => a+b+c+e

private theorem choice_of_slot {B : Board β} {d : Variable → Domain}
    {live : Vars} {R : Values} (mem : Belongs R (palette B d live))
    (v : Variable) (bit : Nat) :
    (if live v then bit else 0) ∈ choices (d v) bit := by
  have left := mem (v,false)
  have right := mem (v,true)
  cases h : live v with
  | false =>
    simp [palette,h] at left
    have n : (d v).frozen.isEmpty = false := by
      by_cases x : (d v).frozen.isEmpty = true
      · rw [List.isEmpty_iff.mp x] at left
        contradiction
      · exact Bool.eq_false_iff.mpr x
    simp [choices,n]
  | true =>
    simp [palette,h] at left right
    have a : (d v).first ≠ [] := by intro e; rw [e] at left; contradiction
    have b : (d v).last ≠ [] := by intro e; rw [e] at right; contradiction
    have aa : (d v).first.isEmpty = false := Bool.eq_false_iff.mpr (a ∘ List.isEmpty_iff.mp)
    have bb : (d v).last.isEmpty = false := Bool.eq_false_iff.mpr (b ∘ List.isEmpty_iff.mp)
    simp only [choices,aa,bb,Bool.false_or,Bool.false_eq_true,↓reduceIte]
    split <;> simp

private def maskOf (u : Vars) : Nat :=
  (if u 0 then 1 else 0) + (if u 1 then 2 else 0) +
    (if u 2 then 4 else 0) + (if u 3 then 8 else 0)

private theorem shape_of_slot {B : Board β} {d : Variable → Domain}
    {live : Vars} {R : Values} (mem : Belongs R (palette B d live)) :
    maskOf live ∈ shapes d := by
  exact List.mem_flatMap.mpr ⟨_,choice_of_slot mem 0 1,
    List.mem_flatMap.mpr ⟨_,choice_of_slot mem 1 2,
      List.mem_flatMap.mpr ⟨_,choice_of_slot mem 2 4,
        List.mem_map.mpr ⟨_,choice_of_slot mem 3 8,rfl⟩⟩⟩⟩

private theorem maskOf_liveOf (i : Nat) (hi : i ∈ List.range 16) :
    maskOf (liveOf i) = i :=
  of_decide_eq_true (List.all_eq_true.mp
    (show (List.range 16).all (fun i => decide (maskOf (liveOf i) = i)) = true by decide)
    i hi)

def viable (E : Machine β) (I : Instance β) (k : Nat → List Slot) (close : GoalCheck) : Bool :=
  (shapes (E.options I)).all (fun i => fastBranch E I i (k i) close)

theorem viable_checked {E : Machine β} {I : Instance β}
    {hint : Nat → List Slot} {close : GoalCheck}
    (ok : viable E I hint close = true) : verified E I hint close = true := by
  apply List.all_eq_true.mpr
  intro i hi
  let d := palette E.B (E.options I) (liveOf i)
  by_cases em : everySlot.any (fun j => (d j).isEmpty) = true
  · unfold branch
    exact if_pos em
  have nonempty (j : Slot) : d j ≠ [] := by
    intro e
    apply em
    exact List.any_eq_true.mpr ⟨j,every_slot j,by simp [e]⟩
  have mem : Belongs (initial d) d := by
    intro j
    have nz := nonempty j
    unfold initial
    cases eq : d j with
    | nil => exact (nz eq).elim
    | cons => exact List.mem_cons_self
  have possible := shape_of_slot mem
  rw [maskOf_liveOf i hi] at possible
  rw [←fastBranch_eq]
  exact List.all_eq_true.mp ok i possible

#print axioms viable_checked

end FormulaAvoidability.B5.Marked
