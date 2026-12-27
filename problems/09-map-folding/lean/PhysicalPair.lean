import CompassEvents
import RowExtension

namespace Morgan.Comb
open Stack Sweep Arches ThreeRows.Rectangles

def axis (p : Bool) (u : Wall) := if p then u.page else !u.page
def layer (u : Wall) (r : Nat) :=
  if r = 0 then (if u.page then u.hi else u.lo)
  else (if u.page then u.lo else u.hi)

def onPage (P : Pages) (p : Bool) (a b : Nat) := P p a b ∨ P p b a

def firstRow (h orient : Bool) := if h then !orient else orient
def lowerDir (p q b : Bool) := if p = q then b else !b
def rowDir (p q h orient : Bool) (r : Nat) :=
  if r = 0 then firstRow h orient else lowerDir p q (firstRow h orient)

def less (x y : Nat) (b : Bool) := if b then x < y else y < x

structure PairedWalls (P : Pages) (p q hit : Bool) (u v : Wall) : Prop where
  phase : v.page = (if p = q then !u.page else u.page)
  sameSide : axis q v = !axis p u
  edge : ∀ r, onPage P (axis p u) (layer u r) (layer v r)
  direction : ∀ r, less (layer u r) (layer v r) (rowDir p q hit u.page r)

variable {P : Pages} {p q h : Bool} {u v : Wall}

theorem onPage.flip {a b : Nat} (t : onPage P p a b) : onPage P p b a := Or.symm t

theorem swap_page {a b c d : Nat} (t : Plane P)
    (ab : onPage P p a b) (cd : onPage P p c d) : Apart a b c d := by
  have aux {x y z w} (h : P p x y) (k : onPage P p z w) : Apart x y z w :=
    k.elim (t h) (fun m => (t h m).symm)
  rcases ab with ab|ab
  · exact aux ab cd
  have n := aux ab cd
  unfold Apart inside at n ⊢; omega

private theorem nested_shape (diff : p ≠ q)
    (ph : u.page = v.page) (a : onPage P (axis p u) u.lo v.lo)
    (b : onPage P (axis p u) u.hi v.hi) (ht : if h then u.wrap v else v.wrap u) :
    PairedWalls P p q h u v := by
  constructor
  · simp [ph,diff]
  · cases p <;> cases q <;> simp [axis,ph] at diff ⊢
  · intro r
    by_cases k : r = 0 <;> cases e : u.page <;>
      simp only [layer,k,if_true,if_false,← ph,e,Bool.false_eq_true] at * <;> assumption
  · intro r
    by_cases k : r = 0 <;> cases e : u.page <;> cases h <;>
      simp [layer,k,← ph,e,less,rowDir,lowerDir,firstRow,diff,Wall.wrap] at ht ⊢ <;> omega

private theorem adjacent_shape
    (ph : v.page = (!u.page))
    (a : onPage P (axis p u) u.lo v.hi)
    (b : onPage P (axis p u) u.hi v.lo)
    (s : if right (pulse h) u.page then u.before v else v.before u)
    (k : u.ok) (l : v.ok) : PairedWalls P p p h u v := by
  constructor
  · simp [ph]
  · cases p <;> simp [axis,ph]
  · intro r
    by_cases t : r = 0 <;> cases e : u.page <;>
      simp [layer,t,ph,e] at * <;> assumption
  · intro r
    unfold Wall.ok at k l
    cases h <;> cases e : u.page <;> by_cases t : r = 0 <;>
      simp [layer,t,ph,e,less,rowDir,lowerDir,firstRow,Wall.before,right,pulse] at s ⊢ <;> omega

theorem local_shape {w : Ranks} (i : Nat)
    (a : (w (i+1)).ok) (b : (w (i+2)).ok)
    (t : Placed w P (localEvent (i+1) p q h)) :
    PairedWalls P p q h (w (i+1)) (w (i+2)) := by
  let u := w (i+1)
  let v := w (i+2)
  have ne : i+1 ≠ i+2 := by omega
  unfold localEvent at t
  split at t
  next eq =>
    subst q
    cases p
    · obtain ⟨hp,dir,low,high⟩ := t
      change u.page = (!v.page) at hp
      have hp' : v.page = !u.page := by rw [hp,Bool.not_not]
      refine adjacent_shape hp' ?_ ?_ ?_ a b
      · change onPage P (!u.page) u.lo v.hi
        rw [← hp']
        exact .inr high
      · change onPage P (!u.page) u.hi v.lo
        rw [← hp']
        exact .inr low
      · change if right (pulse h) v.page then v.before u else u.before v at dir
        change if right (pulse h) u.page then u.before v else v.before u
        rw [hp]
        cases h <;> cases e : v.page <;> simp [pulse,right,e] at * <;> assumption
    · obtain ⟨hp,dir,low,high⟩ := t
      exact adjacent_shape hp (.inl low) (.inl high) dir a b
  next diff =>
    split at t
    next good =>
      obtain ⟨wr,eq,low,high⟩ := t ne
      have az : (if (!p) then !(w (i+1)).page else (w (i+1)).page) = axis p (w (i+1)) :=
        by cases p <;> rfl
      rw [az] at low high
      exact nested_shape diff eq (.inl low) (.inl high) (by rw [if_pos good]; exact wr)
    next bad =>
      obtain ⟨wr,eq,low,high⟩ := t ne.symm
      have az : (if (!p) then !(w (i+2)).page else (w (i+2)).page) = axis p (w (i+1)) :=
        by rw [eq]; cases p <;> rfl
      rw [az] at low high
      exact nested_shape diff eq.symm (.inr low) (.inr high) (by rw [if_neg bad]; exact wr)

end Morgan.Comb
