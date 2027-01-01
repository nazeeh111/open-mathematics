import Direct.RepeatCutLabels
import Mathlib.Data.Rat.Cast.Order

/-!
# From two lists to a labeled tree

All comparisons in this construction are rational. The two lists need
not cover the whole cube, be minimal, or have distinct entries. The
error bound leaves their uncovered mass explicit.
-/

open Finset UniformBarrier Direct.Repetition.Filter
namespace Direct.Repetition.Cut

variable {I U V : Type} [LinearOrder I] {P : U → Finset I} {N : V → Finset I}
  {A : Finset U} {B : Finset V} {t : DT I} {r L k : ℕ}

def blank : Face I := fun _ => none

/-- The target is the function computed by t. No oracle access to t
or its internal nodes enters the construction. -/
structure Lists (P : U → Finset I) (N : V → Finset I)
    (A : Finset U) (B : Finset V) (t : DT I) (r L : ℕ) : Prop where
  positive : ∀ p ∈ A, ∀ x, (∀ i ∈ P p, x i = true) → t.run x = true
  negative : ∀ n ∈ B, ∀ x, (∀ i ∈ N n, x i = false) → t.run x = false
  read : ∀ i, occurs i t ≤ r
  pos_width : ∀ p ∈ A, (P p).card ≤ L
  neg_width : ∀ n ∈ B, (N n).card ≤ L

theorem Lists.context (data : Lists P N A B t r L) :
    RowsOn (rows P N) (A ×ˢ B) blank t (r*L) L := by
  refine RowsOn.of_read ?_ ?_ data.read ?_
  · intro p _
    simp [Live,blank]
  · intro p hp x _
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact ⟨data.positive _ a x,data.negative _ b x⟩
  · intro p hp b
    obtain ⟨a,c⟩ := mem_product.mp hp
    cases b
    · exact data.neg_width _ c
    · exact data.pos_width _ a

variable [Fintype I]

theorem blank_cube : cube (blank : Face I) = univ := by
  ext x
  simp [cube,Fits,blank]

def trials (P : U → Finset I) (N : V → Finset I) (A : Finset U) (B : Finset V) (k n : ℕ) :=
  rounds (rows P N) (k+k) (threshold k : ℚ) n (A ×ˢ B) blank

def learn (P : U → Finset I) (N : V → Finset I) (A : Finset U) (B : Finset V) (k n : ℕ) :=
  output P A (trials P N A B k n)

theorem trials_bound (data : Lists P N A B t r L) (pos : 0 < k)
    (enough : 4*(r*L) ≤ 2^k) (n : ℕ) :
    let u := trials P N A B k n
    let o := learn P N A B k n
    Fresh o blank ∧ depth o ≤ n*(k+k) ∧ o.leaves ≤ 2^(n*(k+k)) ∧
      ((marked (rows P N) (A ×ˢ B) blank u).card : ℚ) / Fintype.card (Input I) ≤
        (A.card : ℚ) * B.card / 2^(n*k) := by
  obtain ⟨fr,dep,_,bad⟩ := repeated (K := ℚ) data.context pos enough n
  have d : depth (learn P N A B k n) ≤ n*(k+k) := (output_depth _ _ _).le.trans dep
  rw [blank_cube,card_univ,card_product,Nat.cast_mul] at bad
  exact ⟨output_fresh _ _ fr,d,(leaves_depth _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) d),bad⟩

open scoped Classical
noncomputable section

def errors (t o : DT I) : Finset (Input I) := univ.filter fun x => o.run x ≠ t.run x

def missed (P : U → Finset I) (N : V → Finset I)
    (A : Finset U) (B : Finset V) (t : DT I) : Finset (Input I) :=
  univ.filter fun x => ¬ Covered P N A B x (t.run x)

/-- Apply this with a set covering all mistakes made on unmarked paths. -/
theorem error_split (data : Lists P N A B t r L) (pos : 0 < k)
    (enough : 4*(r*L) ≤ 2^k) (n : ℕ) (E : Finset (Input I))
    (cover : ∀ x, (learn P N A B k n).run x ≠ t.run x →
      ¬ (run (rows P N) x (A ×ˢ B) (trials P N A B k n)).Nonempty → x ∈ E) :
    ((errors t (learn P N A B k n)).card : ℚ) / Fintype.card (Input I) ≤
      (E.card : ℚ) / Fintype.card (Input I) + (A.card : ℚ) * B.card / 2^(n*k) := by
  let M := marked (rows P N) (A ×ˢ B) blank (trials P N A B k n)
  have sub : errors t (learn P N A B k n) ⊆ E ∪ M := by
    intro x hx
    by_cases h : (run (rows P N) x (A ×ˢ B) (trials P N A B k n)).Nonempty
    · exact mem_union_right _ (mem_filter.mpr ⟨by rw [blank_cube]; exact mem_univ _,h⟩)
    · exact mem_union_left _ (cover x (mem_filter.mp hx).2 h)
  have le := (card_le_card sub).trans (card_union_le E M)
  have p := Nat.cast_nonneg (α := ℚ) (Fintype.card (Input I))
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr le) p).trans ?_
  rw [Nat.cast_add,add_div]
  exact add_le_add le_rfl (trials_bound data pos enough n).2.2.2

theorem list_error (data : Lists P N A B t r L) (pos : 0 < k)
    (enough : 4*(r*L) ≤ 2^k) (n : ℕ) :
    ((errors t (learn P N A B k n)).card : ℚ) / Fintype.card (Input I) ≤
      ((missed P N A B t).card : ℚ) / Fintype.card (Input I) +
        (A.card : ℚ) * B.card / 2^(n*k) := by
  apply error_split data pos enough
  intro x wrong stop
  exact mem_filter.mpr ⟨mem_univ _,fun cov => stop (error_marked _ cov wrong)⟩

end
end Direct.Repetition.Cut
