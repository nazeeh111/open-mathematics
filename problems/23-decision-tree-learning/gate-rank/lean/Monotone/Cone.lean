import Monotone.Chains
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A lower bound for a tree on disjoint blocks of bits. Each block is a
partial two-colour problem. Only the independently supplied constraints
are imposed. True is the designated sign. A change of colour gives the
other direction. -/
namespace CubeTree.Cone
open Tree Finset Function

abbrev Partial (J : Type) := (J → Bool) → Bool → Prop

def agrees {J : Type} (F : Partial J) (t : Tree J) : Prop :=
  ∀ x b, F x b → t.eval x = b

def has {J : Type} (F : Partial J) (b : Bool) : Prop := ∃ x, F x b

def cut {J : Type} (F : Partial J) (j : J) (b : Bool) : Partial J :=
  fun x z => F x z ∧ x j = b

structure Prices {J : Type} (u : Partial J → ℕ) : Prop where
  absent : ∀ F, ¬ has F true → u F = 0
  quiet : ∀ F, ¬ has F false → u F ≤ 1
  split : ∀ F j, u F ≤ u (cut F j false) + u (cut F j true)
  stop : ∀ F t, has F false → agrees F t → u F ≤ 2*t.cherries

variable {I J : Type} [DecidableEq I]

def sectionTree (a : I) (x : I → J → Bool) : Tree (I × J) → Tree J
| .leaf z => .leaf z
| .ask (i,j) l r =>
    if i = a then .ask j (sectionTree a x l) (sectionTree a x r)
    else if x i j then sectionTree a x r else sectionTree a x l

theorem section_cost (a : I) (x : I → J → Bool) (t : Tree (I × J)) :
    (sectionTree a x t).cherries ≤ t.cherries := by
  induction t with
  | leaf => exact le_rfl
  | ask p l r left right =>
    obtain ⟨i,j⟩ := p
    rw [sectionTree,cherries]
    split
    · rw [cherries]
      omega
    · split <;> omega

theorem section_eval (a : I) (x : I → J → Bool) (y : J → Bool) (t : Tree (I × J)) :
    (sectionTree a x t).eval y = t.eval (uncurry (update x a y)) := by
  induction t with
  | leaf => rfl
  | ask p l r left right =>
    obtain ⟨i,j⟩ := p
    by_cases h : i = a
    · subst i
      simp [sectionTree,Tree.eval,uncurry,left,right]
    · simp only [sectionTree,Tree.eval,if_neg h,uncurry,update_of_ne h]
      split
      · exact right
      · exact left

def together (F : I → Partial J) (t : Tree (I × J)) : Prop :=
  (∀ x : I → J → Bool, (∀ i, F i (x i) true) → t.eval (uncurry x) = true) ∧
  (∀ x : I → J → Bool, (∀ i, ∃ b, F i (x i) b) → ∀ i, F i (x i) false → t.eval (uncurry x) = false)

theorem just_one (F : I → Partial J) (t : Tree (I × J)) (a : I) (ok : together F t)
    (pos : ∀ i, has (F i) true) :
    ∃ q : Tree J, agrees (F a) q ∧ q.cherries ≤ t.cherries := by
  choose x hx using pos
  refine ⟨sectionTree a x t,?_,section_cost a x t⟩
  intro y b hy
  rw [section_eval]
  cases b
  · refine ok.2 _ ?_ a (by simpa using hy)
    intro i
    by_cases h : i = a
    · subst i; exact ⟨false,by simpa using hy⟩
    · rw [update_of_ne h]
      exact ⟨true,hx i⟩
  · apply ok.1
    intro i
    by_cases h : i = a
    · subst i; simpa using hy
    · rw [update_of_ne h]
      exact hx i

def fix (F : I → Partial J) (i : I) (j : J) (b : Bool) :=
  update F i (cut (F i) j b)

theorem together_child (F : I → Partial J) {l r : Tree (I × J)} {i : I} {j : J}
    (ok : together F (.ask (i,j) l r)) (b : Bool) :
    together (fix F i j b) (if b then r else l) := by
  constructor
  · intro x hx
    have h : cut (F i) j b (x i) true := by simpa [fix] using hx i
    have e := ok.1 x (by
      intro a
      by_cases ne : a = i
      · subst a; exact h.1
      · simpa [fix,update_of_ne ne] using hx a)
    cases b <;> simpa [Tree.eval,uncurry,h.2] using e
  · intro x live a hx
    have h : F a (x a) false := by
      by_cases ne : a = i
      · subst a
        have g : cut (F i) j b (x i) false := by simpa [fix] using hx
        exact g.1
      · simpa [fix,update_of_ne ne] using hx
    obtain ⟨v,hv⟩ := live i
    have g : cut (F i) j b (x i) v := by simpa [fix] using hv
    have e := ok.2 x (by
      intro z
      by_cases hzi : z = i
      · subst z; exact ⟨v,g.1⟩
      · simpa [fix,update_of_ne hzi] using live z) a h
    cases b <;> simpa [Tree.eval,uncurry,g.2] using e

variable [Fintype I]

theorem fix_prod (F : I → Partial J) (u : Partial J → ℕ) (i : I) (j : J) (b : Bool) :
    (∏ z, u (fix F i j b z)) =
      u (cut (F i) j b) * ∏ z ∈ univ.erase i, u (F z) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp only [fix,update_self]
  congr 1
  apply prod_congr rfl
  intro z hz
  rw [update_of_ne (mem_erase.mp hz).1]

theorem product (F : I → Partial J) (u : Partial J → ℕ) (price : Prices u)
    (t : Tree (I × J)) (ok : together F t) (active : ∃ i, has (F i) false) :
    (∏ i, u (F i)) ≤ 2*t.cherries := by
  classical
  induction t generalizing F with
  | leaf v =>
    by_cases pos : ∀ i, has (F i) true
    · choose x hx using pos
      obtain ⟨i,y,hy⟩ := active
      have neg := ok.2 (update x i y) (by
        intro z
        by_cases h : z = i
        · subst z; exact ⟨false,by simpa using hy⟩
        · exact ⟨true,by simpa [h,update_of_ne h] using hx z⟩) i (by simpa using hy)
      exact False.elim (Bool.false_ne_true (neg.symm.trans (ok.1 x hx)))
    · obtain ⟨i,hi⟩ := not_forall.mp pos
      rw [prod_eq_zero (mem_univ i) (price.absent (F i) hi)]
      exact Nat.zero_le _
  | ask p l r left right =>
    obtain ⟨i,j⟩ := p
    by_cases other : ∃ a, a ≠ i ∧ has (F a) false
    · obtain ⟨a,hai,h⟩ := other
      have neg (b : Bool) : ∃ z, has (fix F i j b z) false :=
        ⟨a,by simpa [fix,update_of_ne hai] using h⟩
      have l0 := left _ (together_child F ok false) (neg false)
      have l1 := right _ (together_child F ok true) (neg true)
      rw [fix_prod] at l0 l1
      have hmul := Nat.mul_le_mul_right (∏ z ∈ univ.erase i, u (F z)) (price.split (F i) j)
      rw [← Finset.mul_prod_erase univ (fun z => u (F z)) (mem_univ i),cherries]
      rw [Nat.add_mul] at hmul
      omega
    · have small (a : I) (ne : a ≠ i) : ¬has (F a) false :=
        fun h => other ⟨a,ne,h⟩
      have bound : (∏ z ∈ univ.erase i, u (F z)) ≤ 1 := by
        have b := Finset.prod_le_prod' (s := univ.erase i)
          (f := fun z => u (F z)) (g := fun _ => (1:ℕ))
          (fun z hz => price.quiet _ (small z (mem_erase.mp hz).1))
        simpa using b
      by_cases pos : ∀ z, has (F z) true
      · obtain ⟨q,good,cost⟩ := just_one F _ i ok pos
        obtain ⟨z,hz⟩ := active
        have eq : z = i := Classical.byContradiction fun e => small z e hz
        subst z
        rw [← Finset.mul_prod_erase univ (fun a => u (F a)) (mem_univ i)]
        refine (Nat.mul_le_mul_left _ bound).trans ?_
        rw [Nat.mul_one]
        exact (price.stop _ q hz good).trans (Nat.mul_le_mul_left 2 cost)
      · obtain ⟨a,h⟩ := not_forall.mp pos
        rw [prod_eq_zero (mem_univ a) (price.absent (F a) h)]
        exact Nat.zero_le _

end CubeTree.Cone
