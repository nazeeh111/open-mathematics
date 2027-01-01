import Barrier.Cube
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pivotal mass at one fixed prefix

A guard may depend on the whole word. For every guarded word we encode
subsets of the missed path positions by replacement patterns. For a fixed
prefix, the output word determines both the original word and the pattern.
The two counts are separated so that the first also applies to samples
with repetitions.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Pivot

variable {I J : Type} [DecidableEq I]

/-- Set a single position to an endpoint of the edge. -/
def endpoint (i : I) (b : Bool) (x : Input I) : Input I :=
  fun k => if k = i then b else x k

/-- Two forcing rows at opposite endpoints, missing at least m of the
earlier tests together. No minimality or uniqueness is required. -/
def Witness (f : Input I → Bool) (i : I) (S : Finset I) (m : ℕ) (x : Input I) : Prop :=
  ∃ N P : Finset I, m ≤ (S \ (N ∪ P)).card ∧
    (∀ y, Agrees N y (endpoint i false x) → f y = false) ∧
    (∀ y, Agrees P y (endpoint i true x) → f y = true)

/-- Agreement on G suffices for membership in E. -/
def Guarded (S : Finset I) (m : ℕ) (E : Finset (Input I)) (x : Input I) : Prop :=
  ∃ G : Finset I, m ≤ (S \ G).card ∧ ∀ y, Agrees G y x → y ∈ E

variable [Fintype I] {S : Finset I} {a x : Input I} {m : ℕ}
    {E : Finset (Input I)} {f : Input I → Bool} {i : I}

def pivots (f : Input I → Bool) (i : I) : Finset (Input I) :=
  univ.filter fun x => f (endpoint i false x) ≠ f (endpoint i true x)

theorem Witness.guarded (h : Witness f i S m x) : Guarded S m (pivots f i) x := by
  obtain ⟨N,P,miss,lo,hi⟩ := h
  rw [pivots]
  refine ⟨N ∪ P,miss,fun y same => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have pin (b : Bool) : Agrees (N ∪ P) (endpoint i b y) (endpoint i b x) := by
    intro j hj
    simp only [endpoint,same j hj]
  rw [lo _ (fun j hj => pin false j (mem_union_left _ hj)),
      hi _ (fun j hj => pin true j (mem_union_right _ hj))]
  decide

def face (S : Finset I) (a : Input I) : Finset (Input I) :=
  univ.filter fun x => Agrees S x a

/-- Original words at the prefix whose replacement by p belongs to E. -/
def slice (S : Finset I) (a : Input I) (E : Finset (Input I)) (p : S → Bool) :=
  (face S a).filter fun x => overwrite S x p ∈ E

theorem mem_slice {p : S → Bool} :
    x ∈ slice S a E p ↔ Agrees S x a ∧ overwrite S x p ∈ E := by
  simp [slice,face]

/-- For one source word, inject the powerset of its own missed positions
into the admissible replacement patterns. -/
theorem patterns (ha : Agrees S x a) (h : Guarded S m E x) :
    2^m ≤ (univ.filter fun p : S → Bool => x ∈ slice S a E p).card := by
  obtain ⟨G,miss,force⟩ := h
  let code (U : Finset I) (j : S) := if j.val ∈ G then x j else decide (j.val ∈ U)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) miss).trans ?_
  rw [← card_powerset]
  apply card_le_card_of_injOn code
  · intro U _
    refine mem_filter.mpr ⟨mem_univ _,mem_slice.mpr ⟨ha,force _ ?_⟩⟩
    intro j hj
    by_cases js : j ∈ S <;> simp [overwrite,js,code,hj]
  intro U hU V hV eq
  have u := mem_powerset.mp (mem_coe.mp hU)
  have v := mem_powerset.mp (mem_coe.mp hV)
  ext j
  by_cases hj : j ∈ S \ G
  · obtain ⟨js,jg⟩ := mem_sdiff.mp hj
    have e := congrFun eq ⟨j,js⟩
    simpa [code,jg] using e
  exact iff_of_false (fun p => hj (u p)) (fun p => hj (v p))

/-- Q is indexed, so equal sample words count with multiplicity. -/
def hits [Fintype J] (Q : J → Input I) (E : Finset (Input I)) : ℕ :=
  (univ.filter fun j => Q j ∈ E).card

theorem incidences [Fintype J] (Q : J → Input I) (C : Finset J)
    (h : ∀ j ∈ C, Agrees S (Q j) a ∧ Guarded S m E (Q j)) :
    C.card * 2^m ≤ ∑ p : S → Bool, hits Q (slice S a E p) := by
  let good (j : J) := univ.filter fun p : S → Bool => Q j ∈ slice S a E p
  calc
    _ = ∑ _j ∈ C, 2^m := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ j ∈ C, (good j).card := sum_le_sum fun j hj =>
      patterns (h j hj).1 (h j hj).2
    _ ≤ ∑ j, (good j).card := sum_le_sum_of_subset (subset_univ C)
    _ = _ := by
      simp only [good,hits,card_filter]
      rw [sum_comm]

/-- For a fixed pattern, restore the old prefix to recover the source.
This gives a bijection to the corresponding part of E. -/
theorem slice_card (S : Finset I) (a : Input I) (E : Finset (Input I)) (p : S → Bool) :
    (slice S a E p).card = (E.filter fun y => (fun j : S => y j) = p).card := by
  let old : S → Bool := fun j => a j
  have undo (x : Input I) (q r : S → Bool) (hr : ∀ j : S, x j = r j) :
      overwrite S (overwrite S x q) r = x := by
    funext j
    by_cases hj : j ∈ S
    · simpa [overwrite,hj] using (hr ⟨j,hj⟩).symm
    simp [overwrite,hj]
  refine card_bij' (fun x _ => overwrite S x p) (fun y _ => overwrite S y old)
    (fun x hx => mem_filter.mpr ⟨(mem_slice.mp hx).2,?_⟩) ?_ ?_ ?_
  · funext j
    simp [overwrite]
  · intro y hy
    obtain ⟨mem,eq⟩ := mem_filter.mp hy
    refine mem_slice.mpr ⟨fun j hj => by simp [overwrite,hj,old],?_⟩
    rwa [undo y old p (congrFun eq)]
  · intro x hx
    exact undo x p old fun j => (mem_slice.mp hx).1 j j.property
  · intro y hy
    exact undo y old p (congrFun (mem_filter.mp hy).2)

theorem sum_slices (S : Finset I) (a : Input I) (E : Finset (Input I)) :
    ∑ p : S → Bool, (slice S a E p).card = E.card := by
  simp only [slice_card]
  simpa using sum_card_fiberwise_eq_card_filter E univ (fun y j => y (j : S))

/-- Exact uniform bound for any event with word-dependent guards. -/
theorem uniform_guarded (C : Finset (Input I))
    (h : ∀ x ∈ C, Agrees S x a ∧ Guarded S m E x) : C.card * 2^m ≤ E.card := by
  have count (A : Finset (Input I)) : hits id A = A.card := by
    unfold hits
    congr 1
    ext x
    simp
  simpa only [count,sum_slices] using incidences id C h

/-- The pivotal mass at a single prefix with opposite forcing rows is at
most 2^(-m) times the total influence in this direction. -/
theorem uniform_pivotal (C : Finset (Input I))
    (h : ∀ x ∈ C, Agrees S x a ∧ Witness f i S m x) :
    C.card * 2^m ≤ (pivots f i).card :=
  uniform_guarded C fun x hx => ⟨(h x hx).1,(h x hx).2.guarded⟩

end Direct.Repetition.Pivot
