import Direct.GrowAccess
import Direct.OracleDNF

/-!
Compile the complete tree, including both subtrees at each branch.
The output is an ordinary decision tree even on an unsuccessful tape.
The query program does not receive a term list or polynomial description.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Oracle
open Reads

variable {I : Type} [DecidableEq I] {d b : ℕ}

theorem build_segment {C : Input I → Fn I → UniformBarrier.Tree I}
    (h : ∀ y, Reads b (C y)) (start : Input I) (xs : List I) :
    Reads (2^xs.length*b) (fun f => segment (fun y => C y f) start xs) := by
  induction xs generalizing start with
  | nil => simpa [segment] using h start
  | cons i xs ih =>
    rw [List.length_cons,pow_succ',mul_assoc,two_mul]
    let l := Function.update start i false
    let r := Function.update start i true
    have both := follow (fun t f => UniformBarrier.Tree.ask i t (segment (fun y => C y f) r xs))
      (ih l) (fun t => (ih r).map (UniformBarrier.Tree.ask i t))
    simpa only [segment,l,r] using both

def budget (n d b : ℕ) := (2^d * probe n d + 1) * 2^((d+1)*b)

theorem recurrence (n d b : ℕ) :
    price n d d + 2^d * budget n d b ≤ budget n d (b+1) := by
  have top := price_bound n d d
  have start : price n d d ≤ budget n d b := by
    have one : 2^d * probe n d+1 ≤ budget n d b :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (by omega : price n d d ≤ 2^d * probe n d + 1).trans one
  have up : price n d d ≤ 2^d * budget n d b :=
    start.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have eq : budget n d (b+1) = 2 * (2^d * budget n d b) := by
    unfold budget
    rw [Nat.mul_succ (d+1) b,pow_add,pow_succ (2:ℕ) d]
    ring
  rw [eq,two_mul]
  exact Nat.add_le_add_right up _

theorem one_le_budget (n d b : ℕ) : 1 ≤ budget n d b :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))

omit [DecidableEq I] in
theorem read_leaf : Reads (I := I) 1
    (fun f => UniformBarrier.Tree.leaf (I := I) (f (fun _ => false))) :=
  (query (fun _ => false)).map UniformBarrier.Tree.leaf

variable [Fintype I]

theorem learn_reads (z : Tape I d) (b : ℕ) :
    Reads (budget (Fintype.card I) d b) (fun f => learn z f b) := by
  induction b with
  | zero =>
    simpa only [learn] using read_leaf.more (one_le_budget (Fintype.card I) d 0)
  | succ b ih =>
    let step := fun (S : {T : Finset I // T.card ≤ d}) (f : Fn I) =>
      if S.val = ∅ then UniformBarrier.Tree.leaf (I := I) (f (fun _ => false))
      else segment (fun y => learn z (pin S.val y f) b) (fun _ => false) S.val.toList
    have next : ∀ S, Reads (2^d * budget (Fintype.card I) d b) (step S) := by
      intro S
      by_cases e : S.val = ∅
      · simp only [step,if_pos e]
        exact read_leaf.more ((one_le_budget _ _ _).trans
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
      · simp only [step,if_neg e]
        have build := build_segment
          (C := fun y f => learn z (pin S.val y f) b)
          (fun y => ih.restrict S.val y) (fun _ => false) S.val.toList
        exact build.more (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (by rw [length_toList]; exact S.property)))
    have costly := follow step (obtain_small z d) next
    simpa only [learn,step] using costly.more (recurrence (Fintype.card I) d b)

/-- One fixed family of decision procedures, indexed only by fair
coins. The same family works for every admissible hidden target. -/
theorem hidden_formula (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) :
    ∃ Q : Tape I w → Program I (UniformBarrier.Tree I),
      (∀ z, (Q z).cost ≤ budget (Fintype.card I) w w) ∧
      (∀ z f, height ((Q z).run f) ≤ w*w ∧ ((Q z).run f).leaves ≤ 2^(w*w)) ∧
      ∀ (f : Fn I) (J : Type) [Fintype J] (P : J → Finset I) (v : J → Input I),
        Formula w f P v →
        3 * Fintype.card (Tape I w) ≤
          4 * (univ.filter fun z => ∀ x, ((Q z).run f).run x = f x).card := by
  have av : ∀ z : Tape I w, Reads (budget (Fintype.card I) w w) (fun f => learn z f w) :=
    fun z => learn_reads z w
  unfold Reads at av
  choose Q cost eq using av
  refine ⟨Q,cost,?_,?_⟩
  · intro z f
    rw [eq]
    exact ⟨depth z f w,(number _).trans (Nat.pow_le_pow_right (by decide) (depth _ _ _))⟩
  · intro f J _ P v h
    simp only [eq]
    exact (learn_disjoint h).2

end Direct.Oracle
