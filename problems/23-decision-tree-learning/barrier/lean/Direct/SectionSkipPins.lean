import Direct.SectionSkipSupport

/-!
# Forcing a record of neighboring gates

A record is the subset of neighboring slots whose answer should be
true. We write only the private positions of nonconstant neighbors.
This leaves the entire group of interest free of new pins and preserves
all gates outside the neighborhood.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Prune

variable {I J : Type} {G : J → Input I → Bool} {B : J → Finset I}
    {F : Face I} {j k : J} {i : I} {b Δ : ℕ}

/-- Setting every private position of a slot to v forces its output. -/
def Forces (B : J → Finset I) (G : J → Input I → Bool) : Prop :=
  ∀ j v x, (∀ i, Depth.exclusive B j i → x i = v) → G j x = v

def owned (B : J → Finset I) (j : J) : Finset I :=
  (B j).filter (Depth.exclusive B j)

theorem mem_owned : i ∈ owned B j ↔ Depth.exclusive B j i :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨h.1, h⟩⟩

def command (B : J → Finset I) (p : Finset J) : Input I :=
  fun i => if ∃ k ∈ p, Depth.exclusive B k i then true else false

variable [DecidableEq J]

theorem command_eq (p : Finset J) (ex : Depth.exclusive B j i) :
    command B p i = decide (j ∈ p) := by
  have yes : (∃ k ∈ p, Depth.exclusive B k i) ↔ j ∈ p := by
    constructor
    · rintro ⟨k, hk, a⟩
      rwa [ex.2 k a.1] at hk
    exact fun h => ⟨j, h, ex⟩
  simp [command, yes]

variable [Fintype J]

def neighbors (B : J → Finset I) (j : J) : Finset J :=
  univ.filter fun k => k ≠ j ∧ ∃ i ∈ B j, i ∈ B k

theorem mem_neighbors :
    k ∈ neighbors B j ↔ k ≠ j ∧ ∃ i ∈ B j, i ∈ B k := by
  simp [neighbors]

theorem not_neighbor (B : J → Finset I) (j : J) : j ∉ neighbors B j :=
  fun h => (mem_neighbors.mp h).1 rfl

theorem related (a : i ∈ B j) (c : i ∈ B k) : k ∈ insert j (neighbors B j) := by
  by_cases h : k = j
  · exact mem_insert.mpr (Or.inl h)
  exact mem_insert_of_mem (mem_neighbors.mpr ⟨h, i, a, c⟩)

/-- Only nonconstant neighbors need pins. -/
def forced (B : J → Finset I) (G : J → Input I → Bool) (F : Face I) (j : J) :=
  ((neighbors B j).filter fun k => Varies (rest (G k) F)).biUnion (owned B)

theorem mem_forced : i ∈ forced B G F j ↔
    ∃ k ∈ neighbors B j, Varies (rest (G k) F) ∧ Depth.exclusive B k i := by
  simp [forced, mem_owned, and_assoc]

theorem forced_free (good : Untouched B G F) (j : J) :
    ∀ i ∈ forced B G F j, F i = none := by
  intro i h
  obtain ⟨k, _, live, ex⟩ := mem_forced.mp h
  exact good k live i ex

theorem forced_out (off : k ∉ neighbors B j) (hi : i ∈ B k) : i ∉ forced B G F j := by
  intro h
  obtain ⟨l, mem, _, ex⟩ := mem_forced.mp h
  exact off ((ex.2 k hi).symm ▸ mem)

theorem forced_size (width : ∀ k, (B k).card ≤ b) (few : (neighbors B j).card ≤ Δ) :
    (forced B G F j).card ≤ Δ*b := by
  unfold forced
  apply card_biUnion_le.trans
  let T := (neighbors B j).filter fun k => Varies (rest (G k) F)
  have bound : ∀ k ∈ T, (owned B k).card ≤ b :=
    fun k _ => (card_filter_le _ _).trans (width k)
  refine (sum_le_sum bound).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.cast_id]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans few)

variable [DecidableEq I]

/-- Actual face after imposing the private bits for a neighbor record. -/
def impose (B : J → Finset I) (G : J → Input I → Bool) (F : Face I) (j : J)
    (p : Finset J) : Face I := assign F (forced B G F j) (command B p)

theorem impose_under (good : Untouched B G F) (j : J) (p : Finset J) :
    Under F (impose B G F j p) :=
  assign_under (forced_free good j) _

theorem imposed_gate (force : Forces B G) (live : Varies (rest (G k) F))
    (near : k ∈ neighbors B j) (p : Finset J) (x : Input I) :
    rest (G k) (impose B G F j p) x = decide (k ∈ p) := by
  apply force k
  intro i ex
  have mem : i ∈ forced B G F j := mem_forced.mpr ⟨k, near, live, ex⟩
  simp [write, impose, assign, mem, command_eq p ex]

theorem preserved_gate (uses : Uses B G) (off : k ∉ neighbors B j) (F : Face I)
    (p : Finset J) (x : Input I) : rest (G k) (impose B G F j p) x = rest (G k) F x := by
  apply uses k
  intro i hi
  simp [write, impose, assign, forced_out off hi]

theorem constant_gate (good : Untouched B G F) (fixed : ¬ Varies (rest (G k) F))
    (j : J) (p : Finset J) (x y : Input I) :
    rest (G k) (impose B G F j p) x = rest (G k) F y := by
  rw [← rest_under (G k) (impose_under good j p)]
  exact Classical.byContradiction fun diff => fixed ⟨_, _, diff⟩

end Direct.Section.Skip
