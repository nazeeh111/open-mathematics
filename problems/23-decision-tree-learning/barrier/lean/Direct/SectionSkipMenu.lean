import Direct.SectionSkipFaces
import Mathlib.Data.List.Sublists

/-!
# Batches from a short list of supports

Try unions of at most d listed supports, then all subsets of width at
most b. Empty slots pad the tuples to length d. The count includes
repetitions. The inputs of the enumeration are just the list and the
two size bounds.
-/

open Finset UniformBarrier
namespace Direct.Section.Skip
open Repetition.Cut

variable {I J : Type} {S : Finset I} {X : List (Finset I)} {d b m : ℕ}

section
variable [DecidableEq I]

def pools (X : List (Finset I)) : ℕ → List (Finset I)
  | 0 => [∅]
  | d+1 => (∅ :: X).flatMap fun A => (pools X d).map (A ∪ ·)

theorem pools_length (le : X.length ≤ m) (d : ℕ) :
    (pools X d).length ≤ (m+1)^d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [pools, pow_succ']
    apply le_trans _ (Nat.mul_le_mul_right ((m+1)^d) (Nat.succ_le_succ le))
    apply flatMap_bound
    intro A _
    rw [List.length_map]
    exact ih

theorem pools_width (width : ∀ A ∈ X, A.card ≤ b) (mem : S ∈ pools X d) :
    S.card ≤ d * b := by
  induction d generalizing S with
  | zero =>
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.zero_le _
  | succ d ih =>
    obtain ⟨A, h, ma⟩ := List.mem_flatMap.mp mem
    obtain ⟨R, hr, rfl⟩ := List.mem_map.mp ma
    have small : A.card ≤ b := by
      rcases List.mem_cons.mp h with rfl | hw
      · exact Nat.zero_le _
      exact width A hw
    rw [Nat.succ_mul, Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add small (ih hr))

theorem empty_pool (X : List (Finset I)) (d : ℕ) : ∅ ∈ pools X d := by
  induction d with
  | zero => exact List.mem_cons_self
  | succ d ih =>
    exact List.mem_flatMap.mpr ⟨∅, List.mem_cons_self,
      List.mem_map.mpr ⟨∅, ih, empty_union _⟩⟩

theorem mem_pools (T : Finset J) (W : J → Finset I) (few : T.card ≤ d)
    (listed : ∀ j ∈ T, W j ∈ ∅ :: X) : T.biUnion W ∈ pools X d := by
  classical
  induction T using Finset.induction_on generalizing d with
  | empty => simpa using empty_pool X d
  | @insert j T new ih =>
    rw [card_insert_of_not_mem new] at few
    cases d with
    | zero => exact (Nat.not_succ_le_zero _ few).elim
    | succ d =>
      have tail := ih (Nat.le_of_succ_le_succ few) (fun k hk => listed k (mem_insert_of_mem hk))
      rw [biUnion_insert]
      exact List.mem_flatMap.mpr ⟨W j, listed j (mem_insert_self _ _),
        List.mem_map.mpr ⟨_, tail, rfl⟩⟩

end

def narrow (b : ℕ) (X : List (Finset I)) := X.filter fun S => decide (S.card ≤ b)

theorem mem_narrow : S ∈ narrow b X ↔ S ∈ X ∧ S.card ≤ b := by
  simp [narrow]

variable [LinearOrder I]

def batches (X : List (Finset I)) (b d : ℕ) : List (Finset I) :=
  narrow b ((pools (narrow b X) d).flatMap fun U =>
    (U.sort (· ≤ ·)).sublists.map List.toFinset)

theorem batches_width (mem : S ∈ batches X b d) : S.card ≤ b :=
  (mem_narrow.mp mem).2

theorem batches_length (le : X.length ≤ m) (b d : ℕ) :
    (batches X b d).length ≤ (m+1)^d * 2^(d*b) := by
  have size : (narrow b X).length ≤ m := (List.length_filter_le _ _).trans le
  refine (List.length_filter_le _ _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (pools_length size d))
  apply flatMap_bound
  intro U hu
  rw [List.length_map, List.length_sublists, length_sort]
  exact Nat.pow_le_pow_right (by decide) (pools_width (fun _ h => (mem_narrow.mp h).2) hu)

theorem mem_batches (T : Finset J) (W : J → Finset I) (few : T.card ≤ d)
    (listed : ∀ j ∈ T, W j = ∅ ∨ W j ∈ X ∧ (W j).card ≤ b)
    (small : S.card ≤ b) (sub : S ⊆ T.biUnion W) : S ∈ batches X b d := by
  have ok (j : J) (h : j ∈ T) : W j ∈ ∅ :: narrow b X :=
    List.mem_cons.mpr ((listed j h).imp_right mem_narrow.mpr)
  let U := (T.biUnion W).sort (· ≤ ·)
  refine mem_narrow.mpr ⟨List.mem_flatMap.mpr ⟨_, mem_pools T W few ok, ?_⟩, small⟩
  refine List.mem_map.mpr ⟨U.filter (fun i => decide (i ∈ S)),
    List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp only [U, List.mem_toFinset, List.mem_filter, mem_sort, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨sub h, h⟩⟩

def batchMenu (data : Face I → List (Finset I)) (b d : ℕ) (F : Face I) :=
  batches (data F) b d

theorem batchMenu_length {data : Face I → List (Finset I)}
    (size : ∀ F, (data F).length ≤ m) (q b d : ℕ) (F : Face I) :
    (table (batchMenu data b d) q F).length ≤
      ((m+1)^d * 2^(d*b) * 3^b + 1)^q :=
  table_length (fun A => batches_length (size A) b d) (fun _ _ h => batches_width h) q F

end Direct.Section.Skip
