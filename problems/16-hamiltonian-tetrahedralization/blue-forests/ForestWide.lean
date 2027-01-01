import ForestContexts

/-!
# A single wide station surrounded by ordinary leaves

Take a five-port patch with all twenty matchings and attach one bottom
triangle. Allow a column on either side, and then any positive run
of leaves separated by columns. With a total of at least two leaves
the child meets the requirements for all continuations. With at least
three leaves the root is full.
-/

namespace ForestWide

open ForestContexts ForestContexts.Walk

set_option maxRecDepth 18000
set_option maxHeartbeats 26000000

def routes : Table :=
  five.flatMap fun r =>
    triangle.filterMap fun s => join [0,3,1,4,6] r [6,2,5] s [6]

def wide : Profile :=
  fun i => match six[i]? with
    | some r => routes.contains r = true
    | none => False

def mask : Nat := 1881753207476084

/-- The advertised six-port table can be obtained by the specified join. -/
theorem codes :
    ((List.range 51).all fun i =>
      mask.testBit i == (match six[i]? with
        | some r => routes.contains r
        | none => false)) = true := by
  decide +kernel

theorem supplies {i : Nat} (hi : i < 51) (hb : mask.testBit i = true) : wide i := by
  have H := (beq_iff_eq.mp (List.all_eq_true.mp codes i (List.mem_range.mpr hi))).symm.trans hb
  unfold wide
  cases h : six[i]? with
  | none => simp [h] at H
  | some r => simpa [h] using H

/-- Follow a short list of single-station operations to a target demand. -/
def path (d : List Nat) : List Op → Nat → Bool
  | [], i => d.contains i
  | g :: gs, i => decide (i < 51) &&
      ((cache g)[i]?.getD []).any (path d gs)

theorem pathOK {X : Profile} {d : List Nat} {gs : List Op} {i : Nat}
    (hx : X i) (h : path d gs i = true) :
    ∃ k ∈ d, execute gs X k := by
  induction gs generalizing X i with
  | nil => exact ⟨i,List.contains_iff_mem.mp h,hx⟩
  | cons g gs ih =>
    obtain ⟨hi,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨k,hk,hp⟩ := List.any_eq_true.mp hr
    have he : cached g i k = true :=
      Bool.and_eq_true_iff.mpr ⟨hi,List.contains_iff_mem.mpr hk⟩
    have hm : applyOp g X k := ⟨i,hx,connects_of_cached he⟩
    exact ih hm hp

def checkStart (t : State) (gs : List Op) (ids : List Nat) : Bool :=
  (requests t).length == ids.length &&
    ((requests t).zip ids).all fun q =>
      decide (q.2 < 51) && (mask.testBit q.2 && path q.1 gs q.2)

theorem initial (t : State) (gs : List Op) (ids : List Nat)
    (hc : checkStart t gs ids = true) {H : Profile} (h : ∀ i, wide i → H i) :
    accepts t (execute gs H) := by
  obtain ⟨hl,hrows⟩ := Bool.and_eq_true_iff.mp hc
  intro d hd
  obtain ⟨k,hk⟩ := zipIndex (beq_iff_eq.mp hl) hd
  obtain ⟨hlt,hrest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrows (d,k) hk)
  obtain ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp hrest
  exact pathOK (h k (supplies (of_decide_eq_true hlt) hb)) hp

def body (H : Profile) (k l : Nat) (i j : Bool) : Profile :=
  execute (rightSide j l) (execute (leftSide i k) H)

theorem twoLeft {H : Profile} (h : ∀ t, wide t → H t) (i : Bool) :
    accepts .leftMany (execute (leftSide i 2) H) := by
  cases i
  · exact initial .leftMany [.lj,.lp,.lj] [
      37, 22, 27, 30, 2, 4, 40, 5, 8, 22, 18, 2, 9, 27, 4, 19, 25, 5, 18, 2, 4,
      15, 15, 11, 24, 6, 5, 20, 6, 24, 5, 5, 32, 6, 5, 2, 18, 4, 18, 5, 18, 5,
      5, 5, 19, 18, 6, 25, 6, 6, 5, 4, 5, 5, 4, 5, 4, 5, 5, 2, 5, 2, 6,
      6, 4, 6, 5, 2, 2, 6, 4, 6, 6, 6, 2, 4, 6, 2, 4] (by decide +kernel) h
  · exact initial .leftMany [.lp,.lj,.lp,.lj] [
      21, 38, 41, 18, 2, 4, 26, 5, 8, 38, 18, 2, 9, 41, 4, 19, 25, 5, 18, 2, 4,
      15, 15, 20, 24, 6, 5, 36, 6, 24, 5, 5, 11, 6, 5, 2, 18, 4, 18, 5, 18, 5,
      5, 5, 19, 18, 6, 25, 6, 6, 5, 4, 5, 5, 4, 5, 4, 5, 5, 2, 5, 2, 6,
      6, 4, 6, 5, 2, 2, 6, 4, 6, 6, 6, 2, 4, 6, 2, 4] (by decide +kernel) h

theorem twoRight {H : Profile} (h : ∀ t, wide t → H t) (i : Bool) :
    accepts .rightMany (execute (rightSide i 2) H) := by
  cases i
  · exact initial .rightMany [.rj,.rp,.rj] [
      26, 15, 22, 18, 2, 4, 2, 11, 15, 20, 10, 40, 38, 43, 31, 45, 32, 36, 43, 10, 20,
      18, 4, 21, 31, 36, 45, 37, 26, 45, 40, 6, 2, 4, 10, 20, 20, 6, 2, 2, 15, 4,
      4, 31, 36, 36, 20, 36, 18, 45, 20, 36, 21, 2, 4, 37, 45, 22, 2, 20, 30, 6, 4,
      38, 6, 2, 40, 36, 36, 6, 42, 43, 2, 38, 36, 4, 42, 6, 6, 36, 6, 6, 6, 2,
      30, 31, 4, 19, 4, 4] (by decide +kernel) h
  · exact initial .rightMany [.rp,.rj,.rp,.rj] [
      21, 24, 21, 18, 4, 2, 4, 10, 24, 20, 20, 37, 37, 45, 36, 43, 31, 36, 45, 20, 20,
      15, 2, 26, 36, 36, 43, 40, 21, 43, 37, 5, 4, 2, 20, 20, 20, 5, 4, 4, 24, 2,
      2, 36, 36, 36, 20, 36, 15, 43, 20, 36, 22, 4, 2, 38, 43, 22, 4, 20, 27, 5, 2,
      38, 5, 4, 37, 36, 36, 5, 41, 43, 4, 38, 36, 2, 41, 5, 5, 36, 5, 5, 5, 2,
      27, 36, 2, 20, 2, 2] (by decide +kernel) h

theorem oneTwo {H : Profile} (h : ∀ t, wide t → H t) (i j : Bool) :
    accepts .rightMany (body H 1 2 i j) := by
  cases i <;> cases j
  · exact initial .rightMany [.lj,.rj,.rp,.rj] [
      8, 15, 2, 18, 2, 4, 2, 19, 15, 6, 4, 40, 40, 38, 31, 37, 32, 36, 36, 9, 2,
      18, 4, 4, 31, 36, 40, 37, 4, 36, 40, 6, 2, 4, 2, 2, 2, 6, 2, 2, 11, 4,
      4, 31, 36, 36, 2, 36, 18, 36, 4, 36, 2, 2, 4, 37, 36, 2, 2, 2, 4, 6, 4,
      40, 6, 2, 40, 36, 20, 6, 40, 38, 2, 36, 36, 4, 36, 6, 2, 36, 6, 6, 2, 2,
      4, 31, 4, 2, 4, 2] (by decide +kernel) h
  · exact initial .rightMany [.lj,.rp,.rj,.rp,.rj] [
      9, 22, 4, 18, 4, 2, 4, 25, 20, 5, 2, 37, 37, 38, 36, 40, 31, 36, 36, 8, 4,
      15, 2, 2, 36, 36, 37, 40, 2, 36, 37, 5, 4, 2, 4, 4, 4, 5, 4, 4, 10, 2,
      2, 36, 36, 36, 2, 36, 15, 36, 2, 36, 4, 4, 2, 40, 36, 4, 4, 4, 2, 5, 2,
      37, 5, 4, 37, 36, 20, 5, 37, 37, 4, 36, 36, 2, 36, 5, 4, 36, 5, 5, 4, 2,
      2, 36, 2, 4, 2, 2] (by decide +kernel) h
  · exact initial .rightMany [.lp,.lj,.rj,.rp,.rj] [
      8, 15, 2, 18, 2, 4, 2, 19, 15, 6, 4, 19, 15, 22, 10, 21, 11, 18, 20, 9, 2,
      18, 4, 4, 10, 15, 26, 18, 4, 20, 18, 6, 2, 4, 2, 2, 2, 6, 2, 2, 15, 4,
      4, 10, 15, 15, 2, 15, 18, 20, 4, 18, 2, 2, 4, 15, 20, 2, 2, 2, 4, 6, 4,
      15, 6, 2, 26, 15, 15, 6, 18, 22, 2, 15, 20, 4, 18, 6, 2, 15, 6, 6, 2, 2,
      4, 10, 4, 2, 4, 2] (by decide +kernel) h
  · exact initial .rightMany [.lp,.lj,.rp,.rj,.rp,.rj] [
      9, 24, 4, 18, 4, 2, 4, 25, 24, 5, 2, 21, 21, 22, 15, 26, 10, 18, 20, 8, 4,
      15, 2, 2, 19, 20, 21, 15, 2, 20, 15, 5, 4, 2, 4, 4, 4, 5, 4, 4, 24, 2,
      2, 19, 20, 20, 2, 15, 15, 20, 2, 15, 4, 4, 2, 24, 20, 4, 4, 4, 2, 5, 2,
      21, 5, 4, 21, 20, 20, 5, 15, 21, 4, 20, 20, 2, 15, 5, 4, 20, 5, 5, 4, 2,
      2, 19, 2, 4, 2, 2] (by decide +kernel) h

theorem balanced {H : Profile} (h : ∀ t, wide t → H t) (i j : Bool) :
    accepts .center (applyOp .bridge (body H 1 1 i j)) := by
  cases i <;> cases j
  · exact initial .center [.lj,.rj,.bridge] [
      6, 15, 24, 5, 4, 6, 5, 20, 9, 6, 6, 26, 6, 4, 6, 19, 2, 5, 5, 36, 15,
      24, 11, 10, 9, 4, 6, 15, 2, 11, 5, 24, 10, 20, 6, 4, 31, 31, 36, 36, 2, 9,
      6, 4, 5, 6, 38, 32, 32, 43, 31, 40, 40, 6, 15, 4, 31, 38, 36, 40, 5, 15, 18,
      6, 15, 4, 32, 36, 31, 37, 36, 36, 18, 9, 2, 2, 4, 5, 18, 27, 4, 6, 6, 4,
      5, 6, 37, 15, 24, 5, 6, 32, 9, 4, 11, 31, 2, 4, 10, 37, 31, 37, 2, 32, 20,
      2, 37, 2, 31, 37, 26, 15, 27, 8, 6, 2, 4, 36, 37, 31, 15, 36, 4, 31, 37, 4,
      4, 6, 5, 6, 5, 6, 4, 4, 4, 11, 10, 4, 4, 36, 31, 36, 6, 40, 6, 10, 6,
      5, 4, 31, 4, 31, 32, 31, 15, 4, 4, 31, 4, 31, 36, 4, 37, 37, 37, 4, 24, 6,
      4, 6, 4, 36, 36, 31, 15, 24, 37, 31, 4, 31, 37, 6, 2, 6, 4, 15, 6, 24, 6,
      4, 36, 36, 5, 6, 2, 6, 6, 4, 6] (by decide +kernel) h
  · exact initial .center [.lj,.rp,.rj,.bridge] [
      5, 22, 15, 18, 2, 5, 18, 20, 8, 5, 5, 21, 5, 2, 5, 25, 4, 18, 18, 36, 22,
      15, 10, 20, 8, 2, 5, 22, 4, 10, 18, 15, 20, 20, 5, 2, 36, 36, 36, 36, 4, 8,
      5, 2, 15, 5, 38, 31, 31, 45, 36, 37, 37, 5, 21, 2, 36, 37, 36, 37, 18, 15, 18,
      5, 20, 2, 31, 36, 36, 37, 36, 36, 18, 8, 4, 4, 2, 18, 18, 22, 2, 5, 5, 2,
      18, 5, 40, 22, 15, 18, 5, 31, 8, 2, 10, 36, 4, 2, 15, 40, 36, 37, 4, 31, 20,
      4, 38, 2, 36, 37, 21, 22, 22, 9, 5, 4, 2, 36, 40, 36, 20, 36, 2, 31, 38, 2,
      2, 5, 8, 5, 15, 5, 2, 2, 2, 10, 20, 2, 2, 36, 36, 36, 5, 37, 5, 20, 5,
      18, 2, 36, 2, 36, 31, 36, 22, 2, 2, 36, 2, 31, 36, 2, 37, 38, 37, 2, 15, 5,
      2, 5, 2, 36, 36, 36, 20, 15, 40, 36, 2, 36, 40, 5, 4, 5, 2, 18, 5, 15, 5,
      2, 36, 36, 18, 5, 4, 5, 5, 2, 5] (by decide +kernel) h
  · exact initial .center [.lp,.lj,.rj,.bridge] [
      6, 15, 24, 5, 4, 6, 5, 11, 9, 6, 6, 10, 6, 4, 6, 19, 2, 5, 5, 18, 15,
      24, 11, 10, 9, 4, 6, 15, 2, 18, 5, 24, 31, 36, 6, 4, 10, 10, 18, 18, 2, 9,
      6, 4, 5, 6, 18, 11, 11, 15, 10, 26, 26, 6, 15, 4, 10, 22, 20, 18, 5, 15, 18,
      6, 15, 4, 11, 20, 10, 21, 18, 20, 18, 9, 2, 2, 4, 5, 11, 10, 4, 6, 6, 4,
      5, 6, 15, 15, 24, 5, 6, 11, 9, 4, 15, 10, 2, 4, 24, 21, 10, 21, 2, 11, 18,
      2, 18, 2, 10, 21, 26, 15, 10, 8, 6, 2, 4, 19, 18, 10, 15, 20, 4, 10, 21, 4,
      4, 6, 5, 6, 5, 6, 4, 4, 4, 11, 10, 4, 4, 18, 10, 18, 6, 26, 6, 15, 6,
      5, 4, 10, 4, 10, 11, 10, 15, 4, 4, 10, 4, 10, 20, 4, 19, 21, 21, 4, 10, 6,
      4, 6, 4, 18, 18, 10, 15, 10, 19, 10, 4, 10, 21, 6, 2, 6, 4, 15, 6, 24, 6,
      4, 15, 18, 5, 6, 2, 6, 6, 4, 6] (by decide +kernel) h
  · exact initial .center [.lp,.lj,.rp,.rj,.bridge] [
      5, 24, 15, 18, 2, 5, 18, 10, 8, 5, 5, 19, 5, 2, 5, 25, 4, 18, 18, 18, 22,
      15, 10, 19, 8, 2, 5, 24, 4, 18, 18, 15, 36, 36, 5, 2, 19, 19, 18, 18, 4, 8,
      5, 2, 15, 5, 18, 10, 10, 24, 15, 21, 21, 5, 24, 2, 18, 21, 20, 15, 18, 15, 18,
      5, 24, 2, 10, 20, 15, 21, 18, 20, 18, 8, 4, 4, 2, 18, 10, 19, 2, 5, 5, 2,
      18, 5, 24, 24, 15, 18, 5, 10, 8, 2, 24, 19, 4, 2, 15, 26, 19, 21, 4, 10, 18,
      4, 15, 2, 15, 21, 21, 18, 15, 9, 5, 4, 2, 20, 18, 15, 24, 20, 2, 10, 22, 2,
      2, 5, 8, 5, 15, 5, 2, 2, 2, 10, 19, 2, 2, 18, 19, 18, 5, 21, 5, 24, 5,
      18, 2, 19, 2, 19, 10, 19, 24, 2, 2, 19, 2, 10, 20, 2, 21, 22, 21, 2, 15, 5,
      2, 5, 2, 18, 18, 15, 24, 15, 25, 15, 2, 15, 26, 5, 4, 5, 2, 18, 5, 15, 5,
      2, 20, 18, 18, 5, 4, 5, 5, 2, 5] (by decide +kernel) h

def Ready (X : Profile) : Prop :=
  accepts .center (applyOp .bridge X) ∧ accepts .done (applyOp .root X)

theorem rightEnough {X : Profile} (h : accepts .rightMany X) : Ready X :=
  ⟨transition .rightMany_bridge h, transition .rightMany_root h⟩

theorem leftEnough {X : Profile} (h : accepts .leftMany X) (l : Nat) (j : Bool) :
    Ready (execute (rightSide j l) X) := by
  have u := (rightLegal 2 l j).preserves h
  cases l with
  | zero => exact ⟨transition .leftMany_bridge u,transition .leftMany_root u⟩
  | succ l => exact rightEnough u

theorem afterTwoLeft {H : Profile} (h : ∀ t, wide t → H t)
    (k l : Nat) (i j : Bool) : Ready (body H (k+2) l i j) := by
  have u := (leftExtra k).preserves (twoLeft h i)
  cases i <;> exact leftEnough u l j

theorem afterTwoRight {H : Profile} (h : ∀ t, wide t → H t)
    (l : Nat) (i j : Bool) : Ready (body H 0 (l+2) i j) := by
  have u := (rightExtra l).preserves (twoRight h j)
  cases j <;> exact rightEnough u

theorem afterOneTwo {H : Profile} (h : ∀ t, wide t → H t)
    (l : Nat) (i j : Bool) : Ready (body H 1 (l+2) i j) := by
  have u := (rightExtra l).preserves (oneTwo h i j)
  cases j <;> exact rightEnough u

theorem child {H : Profile} (h : ∀ t, wide t → H t)
    (k l : Nat) (i j : Bool) (hl : 2 ≤ k+l) :
    accepts .center (applyOp .bridge (body H k l i j)) := by
  cases k with
  | zero =>
    cases l with
    | zero => exact False.elim ((by decide : ¬ (2 ≤ 0)) hl)
    | succ l =>
      cases l with
      | zero => exact False.elim ((by decide : ¬ (2 ≤ 1)) hl)
      | succ l => exact (afterTwoRight h l i j).1
  | succ k =>
    cases k with
    | zero =>
      cases l with
      | zero => exact False.elim ((by decide : ¬ (2 ≤ 1)) hl)
      | succ l =>
        cases l with
        | zero => exact balanced h i j
        | succ l => exact (afterOneTwo h l i j).1
    | succ k => exact (afterTwoLeft h k l i j).1

theorem fullRoot {H : Profile} (h : ∀ t, wide t → H t)
    (k l : Nat) (i j : Bool) (hl : 3 ≤ k+l) :
    ∀ t < 20, applyOp .root (body H k l i j) t := by
  intro t ht
  refine allMatches ?_ ht
  cases k with
  | zero =>
    cases l with
    | zero => exact False.elim ((by decide : ¬ (3 ≤ 0)) hl)
    | succ l =>
      cases l with
      | zero => exact False.elim ((by decide : ¬ (3 ≤ 1)) hl)
      | succ l => exact (afterTwoRight h l i j).2
  | succ k =>
    cases k with
    | zero =>
      cases l with
      | zero => exact False.elim ((by decide : ¬ (3 ≤ 1)) hl)
      | succ l =>
        cases l with
        | zero => exact False.elim ((by decide : ¬ (3 ≤ 2)) hl)
        | succ l => exact (afterOneTwo h l i j).2
    | succ k => exact (afterTwoLeft h k l i j).2

end ForestWide

#print axioms ForestWide.codes
#print axioms ForestWide.initial
#print axioms ForestWide.child
#print axioms ForestWide.fullRoot
