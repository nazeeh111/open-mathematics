import Realizations

/-!
Enumeration of shapes and assignments. Bounds are checked on the formal
gaps before consulting the finite marked tape. A true assignment therefore
satisfies every bit-support test used by the search.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

def maxSpan : List Event → Nat
  | [] => 0
  | e :: es => max e.part.span (maxSpan es)

theorem span_le_maxSpan {e : Event} {es : List Event} (h : e ∈ es) :
    e.part.span ≤ maxSpan es := by
  induction es with
  | nil => contradiction
  | cons a es ih =>
    rw [maxSpan]
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

def space (d : Palette) : List Part → Nat
  | [] => 0
  | .inl u :: xs => u.span + space d xs
  | .inr j :: xs => maxSpan (d j) + space d xs

variable {s : List Part} {B : Board β} {R : Values}
    {d : Palette} {m : Letter → List β} {E : Machine β} {k : Nat}

theorem Belongs.fits (h : Belongs R d) (s : List Part) (B : Board β) :
    (run B R s).span ≤ space d s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    cases a with
    | inl u => exact Nat.add_le_add_left ih u.span
    | inr v => exact Nat.add_le_add (span_le_maxSpan (h v)) ih

theorem Genuine.placed {i j : Option Variable} {z : List Letter}
    (act : Genuine B m (colorAt R true i) (colorAt R false j) (run B R s) z)
    (cap : Contains m k B) (len : (run B R s).span ≤ k) : Placed B R s := by
  obtain ⟨t,h,bind,_⟩ := act
  obtain ⟨p,scan⟩ := cap _ h (by rwa [← bind.1])
  exact ⟨p,bind.2 _ scan⟩

theorem Projects.placed {i : Option Variable} {p : Row Part} {q : Row Letter}
    (act : Projects (edgeOf B m R) i p q) (cap : Contains m k B)
    (mem : s ∈ p.clips) (len : (run B R s).span ≤ k) : Placed B R s := by
  induction act with
  | last good =>
    rw [Row.clips,List.mem_singleton] at mem
    subst s
    exact Genuine.placed good cap len
  | step good _ ih =>
    rcases List.mem_cons.mp mem with rfl | hs
    · exact Genuine.placed good cap len
    · exact ih hs

theorem Images.placed {ps : List (Row Part)} {qs : List (Row Letter)}
    (h : Images B m R ps qs) (cap : Contains m k B) (mem : s ∈ lines ps)
    (len : (run B R s).span ≤ k) : Placed B R s := by
  induction h with
  | nil => simp [lines] at mem
  | cons step _ ih =>
    rcases List.mem_append.mp mem with hm | hm
    · exact step.placed cap hm len
    · exact ih hm

def liveOf (bit : Nat) : Vars := fun v => bit.testBit v.val

theorem every_live (live : Vars) : ∃ i ∈ List.range 16, liveOf i = live := by
  have all : ∀ x y z t : Bool, (List.range 16).any (fun i =>
      liveOf i 0 == x && liveOf i 1 == y && liveOf i 2 == z && liveOf i 3 == t) = true := by
    decide +kernel
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp (all (live 0) (live 1) (live 2) (live 3))
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨i,hi,funext ?_⟩
  intro v
  have cases4 : ∀ a : Variable, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases cases4 v with rfl | rfl | rfl | rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

abbrev GoalCheck := Vars → List (Row Part) → Values → Bool

def branch (E : Machine β) (I : Instance β) (i : Nat)
    (seq : List Slot) (close : GoalCheck) : Bool :=
  let live := liveOf i
  let d := palette E.B (E.options I) live
  let rows := compiled E.B live I.pats
  let clips := lines rows
  if everySlot.any (fun j => (d j).isEmpty) then true
  else clips.all (fun u => decide (space d u ≤ E.k)) &&
    tryOrder E.B d clips seq (close live rows)

def verified (E : Machine β) (I : Instance β) (hint : Nat → List Slot)
    (close : GoalCheck) : Bool :=
  (List.range 16).all (fun i => branch E I i (hint i) close)

theorem verified_sound [DecidableEq β] {n : Nat} {I : Instance β}
    {hint : Nat → List Slot} {close : GoalCheck} (correct : Correct E)
    (ok : verified E I hint close = true)
    (h : Realized I (apply E.m (iterate n))) :
    ∃ live R, Belongs R (palette E.B (E.options I) live) ∧
      FromStage E (compiled E.B live I.pats) R (iterate n) ∧
        close live (compiled E.B live I.pats) R = true := by
  obtain ⟨live,R,belongs,stage⟩ := descends correct h
  obtain ⟨i,hi,rfl⟩ := every_live live
  refine ⟨_,R,belongs,stage,?_⟩
  have branchOK := List.all_eq_true.mp ok i hi
  unfold branch at branchOK
  dsimp only at branchOK
  split at branchOK
  · rename_i emp
    obtain ⟨j,_,e⟩ := List.any_eq_true.mp emp
    have x := belongs j
    rw [List.isEmpty_iff.mp e] at x
    contradiction
  · obtain ⟨fits,test⟩ := Bool.and_eq_true_iff.mp branchOK
    refine tryOrder_sound belongs ?_ test
    intro s mem
    obtain ⟨qs,σ,proj,_⟩ := stage
    exact proj.placed correct.cap mem (Nat.le_trans (belongs.fits s _)
      (of_decide_eq_true (List.all_eq_true.mp fits _ mem)))

#print axioms verified_sound

end FormulaAvoidability.B5.Marked
