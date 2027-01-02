import Direct.RepeatCut
import Mathlib.Data.Finset.Sort

/-!
# Finding one certificate on a cache miss

A positive input can be reduced to a minimal positive one. A negative
input can be increased to a maximal negative one. Both operations use
one pass over the coordinates. The second component records exactly
the inputs at which the pass requests a label.
-/

open Finset UniformBarrier
namespace Direct.Section.Fit.Cache
open Repetition.Cut

variable {I : Type} {f : Input I → Bool} {x y z : Input I} {b : Bool}

/-- Every coordinate of x favorable to b is also favorable in y. -/
abbrev Extends (b : Bool) (x y : Input I) := ∀ i, x i = b → y i = b

theorem Extends.trans (a : Extends b x y) (c : Extends b y z) : Extends b x z :=
  fun i h => c i (a i h)

theorem Extends.label (a : Extends b x y) (up : Monotone f) (eq : f x = b) :
    f y = b := by
  cases b
  · have le : y ≤ x := fun i =>
      (show ∀ u v : Bool, (u = false → v = false) → v ≤ u by decide) _ _ (a i)
    exact (show ∀ u v : Bool, v ≤ u → u = false → v = false by decide) _ _ (up le) eq
  · have le : x ≤ y := fun i =>
      (show ∀ u v : Bool, (u = true → v = true) → u ≤ v by decide) _ _ (a i)
    exact (show ∀ u v : Bool, u ≤ v → u = true → v = true by decide) _ _ (up le) eq

/-- A certificate stores the extremal input and its label. -/
def Minimal (f : Input I → Bool) (r : Input I × Bool) : Prop :=
  f r.1 = r.2 ∧ ∀ y, f y = r.2 → Extends r.2 y r.1 → y = r.1

/-- All certificates together use at most one record per ordinary leaf.
Within a leaf, taking the intersection of the favorable coordinates
of two records preserves the tested bits and hence also the label. -/
theorem minimal_bound (t : DT I) (C : Finset (Input I × Bool))
    (valid : ∀ r ∈ C, Minimal f r)
    (same : ∀ p ∈ C, ∀ q ∈ C, ∀ z : Input I,
      (∀ i, p.1 i = q.1 i → z i = p.1 i) → t.run z = f z) :
    C.card ≤ t.leaves := by
  induction t generalizing C with
  | leaf b =>
    apply card_le_one.mpr
    rintro ⟨x, u⟩ hx ⟨y, v⟩ hy
    have xu : f x = u := (valid _ hx).1
    have yv : f y = v := (valid _ hy).1
    have bx : b = f x := same _ hx _ hx x (fun _ _ => rfl)
    have by' : b = f y := same _ hy _ hy y (fun _ _ => rfl)
    rw [← bx] at xu
    rw [← by'] at yv
    subst u
    subst v
    let z : Input I := fun i => if x i = y i then x i else !b
    have ez : f z = b := (same _ hx _ hy z (fun _ h => if_pos h)).symm
    have common : ∀ i, z i = b → x i = b ∧ y i = b := by
      intro i
      dsimp only [z]
      split
      · rename_i h
        exact fun e => ⟨e, h.symm.trans e⟩
      · simp
    have zx := (valid _ hx).2 _ ez (fun i e => (common i e).1)
    have zy := (valid _ hy).2 _ ez (fun i e => (common i e).2)
    exact Prod.ext (zx.symm.trans zy) rfl
  | ask i l r il ir =>
    rw [← filter_card_add_filter_neg_card_eq_card (fun p => p.1 i = false), Tree.leaves]
    apply Nat.add_le_add
    · apply il _ (fun p h => valid p (mem_filter.mp h).1)
      intro p hp q hq z agree
      obtain ⟨a, u⟩ := mem_filter.mp hp
      obtain ⟨c, v⟩ := mem_filter.mp hq
      have bit : z i = false := (agree i (u.trans v.symm)).trans u
      simpa only [Tree.run, bit, Bool.false_eq_true, if_false] using same p a q c z agree
    · apply ir _ (fun p h => valid p (mem_filter.mp h).1)
      intro p hp q hq z agree
      obtain ⟨a, u⟩ := mem_filter.mp hp
      obtain ⟨c, v⟩ := mem_filter.mp hq
      have left := Bool.eq_true_of_not_eq_false u
      have right := Bool.eq_true_of_not_eq_false v
      have bit : z i = true := (agree i (left.trans right.symm)).trans left
      simpa only [Tree.run, bit, if_true] using same p a q c z agree

variable [DecidableEq I]

def shrink (f : Input I → Bool) (b : Bool) :
    List I → Input I → Input I × List (Input I)
  | [], x => (x, [])
  | i :: is, x =>
    let y := Function.update x i (!b)
    let out := shrink f b is (if f y = b then y else x)
    (out.1, y :: out.2)

theorem shrink_spec (up : Monotone f) (eq : f x = b) (is : List I) :
    let out := shrink f b is x
    f out.1 = b ∧ Extends b out.1 x ∧ out.2.length = is.length ∧
      ∀ y, f y = b → Extends b y out.1 → ∀ j ∈ is, y j = out.1 j := by
  induction is generalizing x with
  | nil => exact ⟨eq, fun _ h => h, rfl, by simp⟩
  | cons i is ih =>
    let u := Function.update x i (!b)
    let w := if f u = b then u else x
    have hw : f w = b := by unfold w; split <;> assumption
    have keep : Extends b w x := by
      intro j hj
      by_cases e : f u = b
      · rw [show w = u from if_pos e] at hj
        by_cases h : j = i
        · simp [u, h] at hj
        simpa [u, h] using hj
      simpa [w, e] using hj
    obtain ⟨label, sub, len, minimal⟩ := ih hw
    refine ⟨label, sub.trans keep, congrArg Nat.succ len, ?_⟩
    intro y fy le j mem
    rcases List.mem_cons.mp mem with rfl | old
    · apply (show ∀ a c b : Bool, (a = b ↔ c = b) → a = c by decide) _ _ b
      refine ⟨le _, ?_⟩
      intro good
      by_contra lost
      have small : Extends b y u := by
        intro k h
        have ne : k ≠ j := by rintro rfl; exact lost h
        simpa [u, ne] using (le.trans (sub.trans keep)) k h
      have fw : w = u := if_pos (small.label up fy)
      have bad := sub _ good
      rw [fw] at bad
      simp [u] at bad
    exact minimal y fy le j old

/-- Changing any labels outside the query transcript leaves the pass unchanged. -/
theorem shrink_congr (g : Input I → Bool) (is : List I)
    (agree : ∀ y ∈ (shrink f b is x).2, f y = g y) :
    shrink f b is x = shrink g b is x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [shrink] at agree
    have first := agree _ List.mem_cons_self
    have rest := ih (x := if f (Function.update x i (!b)) = b
      then Function.update x i (!b) else x) (fun _ mem => agree _ (List.mem_cons_of_mem _ mem))
    rw [shrink, shrink, rest, first]

end Direct.Section.Fit.Cache
