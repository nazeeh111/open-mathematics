import Direct.OrderedTrie
import Mathlib.Data.Finset.Prod

/-!
# A query ledger for the prefix search

A successful visit charges its prefix once. Each negative search
produces a distinct maximal negative, with at most n further probes.
Define the ledger using insertion lemmas, so that an attempted repeat
has to pass the cache check before it can count again.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Ordered

variable {I : Type} [Fintype I] {f : Finset I → Prop} {n : ℕ}

def prefixes (f : Finset I → Prop) (n : ℕ) (P : ℕ → Finset I) :=
  ((range (n+1)) ×ˢ (lows f)).image fun z => (z.1, z.2 ∩ P z.1)

theorem prefix_count (f : Finset I → Prop) (n : ℕ) (P : ℕ → Finset I) :
    (prefixes f n P).card ≤ (n+1) * (lows f).card := by
  unfold prefixes
  refine card_image_le.trans ?_
  rw [card_product, card_range]

theorem charge {P : ℕ → Finset I} {j : ℕ} {A x : Finset I} (len : j ≤ n)
    (h : Test f (P j) A x) (yes : f x) : (j,A) ∈ prefixes f n P := by
  obtain ⟨b,hb,eq,_⟩ := newly_found h yes
  exact mem_image.mpr ⟨(j,b),mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le len),mem_filter.mpr ⟨mem_univ _,hb⟩⟩,
    Prod.ext rfl eq⟩

/-- The counts are pre-cache upper bounds. A negative transaction must
first survive the global test for a previously stored upper word. -/
inductive Run (f : Finset I → Prop) (n : ℕ) (P : ℕ → Finset I) :
    Finset (ℕ × Finset I) → Finset (Finset I) → ℕ → Prop
  | start : Run f n P ∅ ∅ 0
  | success {U Z q j A x} (sofar : Run f n P U Z q)
      (fresh : (j,A) ∉ U) (len : j ≤ n) (candidate : Test f (P j) A x) (yes : f x) :
      Run f n P (insert (j,A) U) Z (q+1)
  | reject {U Z q x y steps} (sofar : Run f n P U Z q)
      (novel : ∀ z ∈ Z, ¬ x ⊆ z) (larger : x ⊆ y) (last : Last f y) (limit : steps ≤ n) :
      Run f n P U (insert y Z) (q+1+steps)

variable {P : ℕ → Finset I} {U : Finset (ℕ × Finset I)} {Z : Finset (Finset I)} {q : ℕ}

theorem account (h : Run f n P U Z q) :
    U ⊆ prefixes f n P ∧ Z ⊆ highs f ∧ q ≤ U.card + (n+1)*Z.card := by
  induction h with
  | start => simp
  | success _ fresh len cand yes ih =>
    obtain ⟨a,b,c⟩ := ih
    refine ⟨insert_subset (charge len cand yes) a,b,?_⟩
    rw [card_insert_of_not_mem fresh]
    omega
  | @reject U Z q x y steps _ novel larger last limit ih =>
    obtain ⟨a,b,c⟩ := ih
    have absent : y ∉ Z := fun mem => novel y mem larger
    refine ⟨a,insert_subset (mem_filter.mpr ⟨mem_univ _,last⟩) b,?_⟩
    rw [card_insert_of_not_mem absent,Nat.mul_succ]
    omega

theorem queries {t : Tree I} (exactly : ∀ z, t.read z ↔ f z)
    (h : Run f n P U Z q) : q ≤ (n+1)*t.size := by
  obtain ⟨a,b,c⟩ := account h
  calc
    _ ≤ U.card + (n+1)*Z.card := c
    _ ≤ (n+1)*(lows f).card + (n+1)*(highs f).card :=
      add_le_add ((card_le_card a).trans (prefix_count f n P))
        (Nat.mul_le_mul_left _ (card_le_card b))
    _ ≤ (n+1)*t.size := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (Tree.boundary exactly)

end Direct.Ordered
