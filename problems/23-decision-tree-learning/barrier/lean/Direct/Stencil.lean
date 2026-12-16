import Direct.Rare
import Direct.OracleDNF

/-! From a stable read set on successful inputs to an actual finite
unambiguous DNF, with an exact dyadic numerator. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Windows

variable {I : Type} [DecidableEq I] {w : ℕ} {P : Input I → Prop}

structure Certificate (P : Input I → Prop) (w : ℕ) where
  support : Input I → Finset I
  small : ∀ x, P x → (support x).card ≤ w
  stable : ∀ x, P x → ∀ y, Agrees (support x) y x → P y ∧ support y = support x

def pattern (T : Input I → Finset I) (x : Input I) :=
  (T x,fun i : I => if i ∈ T x then x i else false)

theorem pattern_eq (T : Input I → Finset I) (x y : Input I)
    (eq : T y = T x) (agree : Agrees (T x) y x) : pattern T y = pattern T x := by
  unfold pattern
  rw [eq]
  congr 1
  funext i
  by_cases h : i ∈ T x
  · simp [h,agree i h]
  simp [h]

variable [Fintype I]

def records (c : Certificate P w) :=
  (univ.filter P).image (pattern c.support)

theorem Certificate.matches (c : Certificate P w) (r : records c) (y : Input I) :
    Agrees r.val.1 y r.val.2 ↔ P y ∧ pattern c.support y = r.val := by
  rcases r with ⟨r,hr⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  constructor
  · intro h
    have same : Agrees (c.support x) y x := by
      intro i hi
      exact (h i hi).trans (if_pos hi)
    have a := c.stable x (mem_filter.mp hx).2 y same
    exact ⟨a.1,pattern_eq _ _ _ a.2 same⟩
  rintro ⟨_,ey⟩
  change pattern c.support y = pattern c.support x at ey
  change Agrees (pattern c.support x).1 y (pattern c.support x).2
  rw [← ey]
  exact fun i hi => (if_pos hi).symm

theorem Certificate.form (c : Certificate P w) :
    Formula w (fun x => decide (P x))
      (fun r : records c => r.val.1) (fun r => r.val.2) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨r,hr⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact c.small x (mem_filter.mp hx).2
  · intro x i j hi hj
    exact Subtype.ext (((c.matches i x).mp hi).2.symm.trans ((c.matches j x).mp hj).2)
  · intro x
    rw [decide_eq_true_eq]
    constructor
    · intro hx
      let r : records c := ⟨pattern c.support x,mem_image.mpr
        ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩⟩
      exact ⟨r,(c.matches r x).mpr ⟨hx,rfl⟩⟩
    rintro ⟨r,hr⟩
    exact ((c.matches r x).mp hr).1

theorem equal_pins (S : Finset I) (v : Input I) :
    mass (fun x => Agrees S x v) * 2^S.card = Fintype.card (Input I) := by
  let E := univ.filter fun x => Agrees S x v
  have one := pinned_bound E S v (fun x hx => (mem_filter.mp hx).2)
  have two : (univ : Finset (Input I)).card ≤ E.card * 2^S.card := by
    apply refill_bound _ _ _ v
    intro x _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    simp [overwrite,hi]
  rw [card_univ] at two
  rw [mass_eq (fun x => Agrees S x v)]
  exact le_antisymm one two

theorem Certificate.integral (c : Certificate P w) :
    ∃ a : ℕ, mass P * 2^w = a * Fintype.card (Input I) := by
  let J := records c
  let E := fun r : J => univ.filter fun x => Agrees r.val.1 x r.val.2
  have decomp : univ.filter P = univ.biUnion E := by
    ext x
    rw [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨_,hx⟩
      obtain ⟨r,hr⟩ := (c.form.2.2 x).mp (decide_eq_true hx)
      exact ⟨r,mem_univ _,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
    rintro ⟨r,_,hr⟩
    exact ⟨mem_univ _,((c.matches r x).mp (mem_filter.mp hr).2).1⟩
  have disj : (↑(univ : Finset J) : Set J).PairwiseDisjoint E := by
    intro r _ s _ ne
    apply disjoint_left.mpr
    exact fun x hx hy => ne (c.form.2.1 x r s (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  refine ⟨∑ r : J, 2^(w-r.val.1.card),?_⟩
  unfold mass
  rw [decomp,card_biUnion disj,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  have pieces : (E r).card * 2^(r.val.1.card) = Fintype.card (Input I) := by
    have e := equal_pins r.val.1 r.val.2
    rw [mass_eq _] at e
    exact e
  rw [← pieces,← mul_assoc,mul_comm (2^(w-r.val.1.card)),mul_assoc,← pow_add,
    Nat.sub_add_cancel (c.form.1 r)]

end Direct.Windows
