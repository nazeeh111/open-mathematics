import Direct.OracleTree

/-! What a depth bound implies for the least influence. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Storage
set_option maxHeartbeats 1900000

open UniformBarrier Direct.Oracle
variable {I : Type} [DecidableEq I]
abbrev DT (I : Type) := UniformBarrier.Tree I

def changes (T : DT I) (x : Input I) (i : I) : Prop :=
  T.run (Function.update x i (! x i)) ≠ T.run x

theorem child (i : I) (l r : DT I) (x : Input I) (j : I) (hne : j ≠ i) :
    changes (.ask i l r) x j ↔ changes (if x i then r else l) x j := by
  cases b : x i <;> simp [changes,UniformBarrier.Tree.run,Function.update_of_ne hne.symm,b]

variable [Fintype I]
def active (T : DT I) (x : Input I) (S : Finset I) :=
  (univ \ S).filter (changes T x)

theorem sense (T : DT I) (x : Input I) :
    (active T x ∅).card ≤ height T := by
  induction T with
  | leaf b => simp [active,show ∀ (x : Input I), changes (.leaf b) x = fun _ => False by
        intro x; funext j; simp [changes,UniformBarrier.Tree.run]]
  | ask i l r left right =>
    have sub : active (.ask i l r) x ∅ ⊆ insert i (active (if x i then r else l) x ∅) := by
      intro j hj
      by_cases eq : j = i
      · exact mem_insert.mpr (.inl eq)
      obtain ⟨m,c⟩ := mem_filter.mp hj
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨m,(child i l r x j eq).mp c⟩))
    have h := (card_le_card sub).trans (card_insert_le _ _)
    rw [height]
    split at h <;> omega

/-- The first a levels leave at most D-a possible changes per
input among all coordinates not seen above the cut. -/
theorem levels (T : DT I) (a : ℕ) :
    ∃ S : Finset I, S.card + 1 ≤ 2^a ∧
      ∀ x, (active T x S).card ≤ height T - a := by
  induction T generalizing a with
  | leaf b =>
    exact ⟨∅,by simpa using Nat.one_le_two_pow (n := a),
      by simp [active,show ∀ (x : Input I), changes (.leaf b) x = fun _ => False by
        intro x; funext j; simp [changes,UniformBarrier.Tree.run]]⟩
  | ask i l r left right =>
    cases a with
    | zero => exact ⟨∅,by simp,fun x => sense _ _⟩
    | succ a =>
      obtain ⟨L,ls,lh⟩ := left a
      obtain ⟨R,rs,rh⟩ := right a
      refine ⟨insert i (L ∪ R),?_,?_⟩
      · have h := card_union_le L R
        have q := card_insert_le i (L ∪ R)
        rw [pow_succ]
        omega
      intro x
      have sub : active (.ask i l r) x (insert i (L ∪ R)) ⊆
          active (if x i then r else l) x (if x i then R else L) := by
        intro j hj
        obtain ⟨m,c⟩ := mem_filter.mp hj
        have off := (mem_sdiff.mp m).2
        simp only [mem_insert,mem_union,not_or] at off
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,(child i l r x j off.1).mp c⟩
        split
        · exact off.2.2
        exact off.2.1
      have h := card_le_card sub
      specialize lh x
      specialize rh x
      rw [height]
      split at h <;> omega

def count (T : DT I) (i : I) :=
  (univ.filter fun x => changes T x i).card

/-- Integer form of the influence bound. The set A need not include
the dummy coordinates. No promise on the labels or on repeated tests. -/
theorem ceiling_influence (T : DT I) (A : Finset I) (a m : ℕ)
    (h : ∀ i ∈ A, m ≤ count T i) :
    (A.card + 1 - 2^a)*m ≤ (height T - a)*Fintype.card (Input I) := by
  obtain ⟨S,size,limited⟩ := levels T a
  have many : A.card + 1 - 2^a ≤ (A \ S).card := by
    have parts := card_sdiff_add_card_inter A S
    have le : (A ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  calc
    _ ≤ (A \ S).card*m := Nat.mul_le_mul_right _ many
    _ = ∑ _i ∈ A \ S, m := by simp
    _ ≤ ∑ i ∈ A \ S, count T i :=
      sum_le_sum fun i hi => h i (mem_sdiff.mp hi).1
    _ = ∑ x : Input I, ((A \ S).filter (changes T x)).card := by
      simp only [count,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x : Input I, (height T - a) := by
      refine sum_le_sum fun x _ => le_trans (card_le_card ?_) (limited x)
      exact filter_subset_filter _ (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    _ = _ := by simp [Nat.mul_comm]

end Direct.Storage
