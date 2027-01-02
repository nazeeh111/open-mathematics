import Direct.SectionSkipSwitch

/-!
# A greedy sweep along a changing edge

A single word represents two endpoints, with the anchor set to false and
true. Only the target labels decide whether an attempted change survives.
The tape at each position supplies an enable flag, a value and a final pin
flag. The prescriptions on it are used for the proof alone.
-/

open Finset UniformBarrier
namespace Direct.Section.Edge
open Repetition.Cut Splice Skip

abbrev Tape (I : Type) := Input (I × Fin 3)

variable {I J : Type} [DecidableEq I] {f : Event I} {v i : I} {x y : Input I}
    {z : Tape I} {B : J → Finset I} {G : J → Event I} {H : Event J} {j k : J}

/-- Try one common overwrite, always leaving the anchor alone. -/
def attempt (f : Event I) (v : I) (z : Tape I) (x : Input I) (i : I) : Input I :=
  if i ≠ v ∧ z (i, 0) = true ∧ edge f v (Splice.pin i (z (i, 1)) x) = true
  then Splice.pin i (z (i, 1)) x else x

def sweep (f : Event I) (v : I) (z : Tape I) (x : Input I) (order : List I) :=
  order.foldl (attempt f v z) x

def pins (v : I) (z : Tape I) (y : Input I) : Face I :=
  fun i => if i ≠ v ∧ z (i, 2) = true then some (y i) else none

def trial (f : Event I) (v : I) (z : Tape I) (x : Input I) (order : List I) :=
  pins v z (sweep f v z x order)

theorem sweep_edge (start : edge f v x = true) (z : Tape I) (order : List I) :
    edge f v (sweep f v z x order) = true := by
  induction order generalizing x with
  | nil => exact start
  | cons i order ih =>
    apply ih
    unfold attempt
    split
    · rename_i ok
      exact ok.2.2
    · exact start

theorem sweep_skip (f : Event I) (v : I) (x : Input I)
    (order : List I) (skip : z (i, 0) = false) : sweep f v z x order i = x i := by
  induction order generalizing x with
  | nil => rfl
  | cons p order ih =>
    refine (ih (attempt f v z x p)).trans ?_
    by_cases e : i = p
    · subst p
      simp [attempt, skip]
    unfold attempt
    split <;> simp [Splice.pin, e]

/-- Writing a monotone Boolean function's current answer into one input
preserves the answer. -/
theorem own_answer {g : Event I} (up : Monotone g) (x : Input I) (i : I) :
    g (Splice.pin i (g x) x) = g x := by
  cases h : g x with
  | false =>
    refine le_antisymm (le_trans (up ?_) h.le) (by simp)
    intro p
    by_cases e : p = i <;> simp [Splice.pin, e]
  | true =>
    refine le_antisymm (by simp) (le_trans h.ge (up ?_))
    intro p
    by_cases e : p = i <;> simp [Splice.pin, e]

theorem pin_outside (uses : Uses B G) (off : i ∉ B k) (b : Bool) (x : Input I) :
    G k (Splice.pin i b x) = G k x :=
  uses k _ _ fun p hp => by simp [Splice.pin, show p ≠ i from fun e => off (e ▸ hp)]

variable [DecidableEq J] [Fintype J]

/-- The required values refer to the initial edge, even after arbitrary
unrelated changes have been tried and possibly rejected. -/
structure Follows (B : J → Finset I) (G : J → Event I) (j : J) (x : Input I)
    (z : Tape I) : Prop where
  avoid : ∀ p ∈ B j, z (p, 0) = false
  free : ∀ p ∈ B j, z (p, 2) = false
  shared : ∀ k ∈ neighbors B j, ∀ p ∈ B k, ¬ Depth.exclusive B k p → z (p, 0) = false
  set : ∀ k ∈ neighbors B j, ∀ p, Depth.exclusive B k p →
    z (p, 0) = true ∧ z (p, 1) = G k x ∧ z (p, 2) = true

theorem Follows.stable (h : Follows B G j x z) (uses : Uses B G)
    (up : ∀ a, Monotone (G a)) (near : k ∈ neighbors B j) (f : Event I) (v : I)
    (order : List I) (old : G k y = G k x) : G k (sweep f v z y order) = G k x := by
  induction order generalizing y with
  | nil => exact old
  | cons p order ih =>
    apply ih
    unfold attempt
    split
    · rename_i ok
      by_cases mem : p ∈ B k
      · have ex : Depth.exclusive B k p := by
          by_contra shared
          exact Bool.noConfusion (ok.2.1.symm.trans (h.shared k near p mem shared))
        rw [(h.set k near p ex).2.1, ← old, own_answer (up k)]
      exact (pin_outside uses mem _ _).trans old
    exact old

/-- Every prescribed overwrite is accepted at any prefix of the sweep. -/
theorem Follows.accept (h : Follows B G j x z) (uses : Uses B G)
    (up : ∀ a, Monotone (G a)) (comp : ∀ w, f w = H (fun a => G a w))
    (anchor : Depth.exclusive B j v) (start : edge f v x = true)
    (near : k ∈ neighbors B j) (ex : Depth.exclusive B k i) (order : List I) :
    let w := sweep f v z x order
    edge f v (Splice.pin i (z (i, 1)) w) = true ∧
      attempt f v z w i = Splice.pin i (G k x) w := by
  let w := sweep f v z x order
  obtain ⟨enabled, val, _⟩ := h.set k near i ex
  have off : v ∉ B k := fun hv => (mem_neighbors.mp near).1 (anchor.2 k hv)
  have ne : i ≠ v := fun e => off (e ▸ ex.1)
  have same (b : Bool) :
      f (Splice.pin v b (Splice.pin i (z (i, 1)) w)) = f (Splice.pin v b w) := by
    rw [comp, comp]
    apply congrArg H
    funext a
    by_cases eq : a = k
    · subst a
      have stable : G k w = G k x := h.stable uses up near f v order rfl
      rw [pin_outside uses off, pin_outside uses off, val, ← stable, own_answer (up k)]
    apply uses
    intro p hp
    have diff : p ≠ i := fun e => eq (ex.2 a (e ▸ hp))
    simp [Splice.pin, diff]
  have yes : edge f v (Splice.pin i (z (i, 1)) w) = true := by
    rw [edge, same, same]
    exact sweep_edge start z order
  exact ⟨yes, (if_pos ⟨ne, enabled, yes⟩).trans (by rw [val])⟩

/-- Repeated visits are harmless. A private position has the required
value after its last visit. -/
theorem Follows.written (h : Follows B G j x z) (uses : Uses B G)
    (up : ∀ a, Monotone (G a)) (comp : ∀ w, f w = H (fun a => G a w))
    (anchor : Depth.exclusive B j v) (start : edge f v x = true)
    (near : k ∈ neighbors B j) (ex : Depth.exclusive B k i) {order : List I}
    (mem : i ∈ order) : sweep f v z x order i = G k x := by
  induction order using List.reverseRecOn with
  | nil => simp at mem
  | append_singleton l p ih =>
    rw [sweep, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change attempt f v z (sweep f v z x l) p i = _
    by_cases e : i = p
    · subst p
      rw [(h.accept uses up comp anchor start near ex l).2]
      simp [Splice.pin]
    have old := ih (by simpa [e] using mem)
    unfold attempt
    split <;> simp [Splice.pin, e, old]

end Direct.Section.Edge
