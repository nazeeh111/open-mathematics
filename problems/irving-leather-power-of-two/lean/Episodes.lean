import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Assigning a mixed pair to the end of its episode

Every mixed pair is charged to a particular returning core person or
to a person still outside at the end. A return pair can end at most two
episodes. Using explicit labels for the outsiders proves the counting
inequality for these charges.
-/
namespace IrvingLeather.Episodes
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000
variable {A B : Type}

theorem slots (items : Finset A) (owners : Finset B) (p : A → B) (label : A → ℕ)
    (amount : B → ℕ)
    (valid : ∀ a ∈ items, p a ∈ owners)
    (fits : ∀ a ∈ items, label a < amount (p a))
    (distinct : ∀ a ∈ items, ∀ b ∈ items, p a = p b → label a = label b → a = b) :
    #items ≤ ∑ b ∈ owners, amount b := by
  let f : A → Σ _ : B, ℕ := fun a => ⟨p a,label a⟩
  have sub : items.image f ⊆ owners.sigma (fun b => range (amount b)) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact mem_sigma.mpr ⟨valid a ha,mem_range.mpr (fits a ha)⟩
  have inj : Set.InjOn f items := by
    intro a ha b hb h
    exact distinct a ha b hb (congrArg Sigma.fst h)
      (congrArg (fun x : Σ _ : B, ℕ => x.2) h)
  have bound := card_le_card sub
  simpa only [card_image_of_injOn inj,card_sigma,card_range] using bound

/-- For a mixed pair encoded by a position on an individual line,
assign the first later return on that line. -/
def next (returns : Finset ℕ) (stop pos : ℕ) : ℕ :=
  ((returns.filter fun r => pos < r) ∪ {stop}).min' (by
    exact ⟨stop,mem_union_right _ (mem_singleton_self _)⟩)

theorem next_spec (returns : Finset ℕ) {stop pos : ℕ} (lt : pos < stop) :
    pos < next returns stop pos ∧
    (next returns stop pos ∈ returns ∨ next returns stop pos = stop) ∧
    ∀ u ∈ returns, pos < u → next returns stop pos ≤ u := by
  unfold next
  refine ⟨?_,?_,fun u hu h => min'_le _ _ (mem_union_left _ (mem_filter.mpr ⟨hu,h⟩))⟩
  · rcases mem_union.mp (min'_mem ((returns.filter fun r => pos < r) ∪ {stop}) ⟨stop,mem_union_right _ (mem_singleton_self _)⟩) with a | b
    · exact (mem_filter.mp a).2
    · exact lt.trans_eq (mem_singleton.mp b).symm
  · rcases mem_union.mp (min'_mem ((returns.filter fun r => pos < r) ∪ {stop}) ⟨stop,mem_union_right _ (mem_singleton_self _)⟩) with a | b
    · exact Or.inl (mem_filter.mp a).1
    · exact Or.inr (mem_singleton.mp b)

/-- At a return time the owner can use all outsider labels so far.
The last time stop permits the entire final supply. -/
theorem line (cross returns : Finset ℕ) (stop : ℕ) (outsider limit : ℕ → ℕ)
    (earlier : ∀ p ∈ cross, p < stop)
    (arrived : ∀ p ∈ cross, outsider p < limit p) (growth : Monotone limit)
    (noReturn : Set.InjOn outsider cross) :
    #cross ≤ ∑ r ∈ insert stop returns, limit r := by
  apply slots cross _ (next returns stop) outsider limit
  · intro p hp
    rcases (next_spec returns (earlier p hp)).2.1 with h | h
    · exact mem_insert_of_mem h
    · exact mem_insert.mpr (Or.inl h)
  · intro p hp
    exact (arrived p hp).trans_le (growth (next_spec returns (earlier p hp)).1.le)
  · exact fun _ h _ k _ e => noReturn h k e

/-- Sum over the core pairs formed after the initial segment. Only
one person can return to a given new pair in stage one except at a
charged event. In later stages two are allowed. -/
theorem general (returns : Finset A) (time ends : A → ℕ) (errors : ℕ)
    (one : #(returns.filter fun p => time p = 1 ∧ ends p = 2) ≤ errors)
    (two : ∀ p ∈ returns, ends p ≤ 2) :
    (∑ p ∈ returns, ends p*time p) + #(returns.filter fun p => time p = 1) ≤
    2*(∑ p ∈ returns, time p) + errors := by
  have bound (p : A) (hp : p ∈ returns) :
      ends p*time p + (if time p = 1 then 1 else 0) ≤
        2*time p + (if time p = 1 ∧ ends p = 2 then 1 else 0) := by
    by_cases h : time p = 1
    · have g := two p hp
      simp only [h,mul_one,↓reduceIte,true_and]
      split <;> omega
    · simpa [h] using Nat.mul_le_mul_right (time p) (two p hp)
  have g := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at g
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at g
  exact g.trans (Nat.add_le_add_left one _)

theorem swaps (returns : Finset A) (time ends : A → ℕ) (j outer : ℕ)
    (double : #(returns.filter fun p => ends p = 2) ≤ outer)
    (two : ∀ p ∈ returns, ends p ≤ 2)
    (last : ∀ p ∈ returns, time p ≤ j) :
    (∑ p ∈ returns, ends p*time p) ≤ (∑ p ∈ returns, time p) + j*outer := by
  have bound (p : A) (hp : p ∈ returns) :
      ends p*time p ≤ time p + (if ends p = 2 then j else 0) := by
    have g := two p hp
    have h := last p hp
    split
    · rename_i e
      rw [e]
      omega
    · exact le_trans (Nat.mul_le_mul_right _ (show ends p ≤ 1 by omega)) (by simp)
  have g := sum_le_sum bound
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ j] at g
  exact g.trans (Nat.add_le_add_left (Nat.mul_le_mul_left j double) _)

#print axioms slots
#print axioms next_spec
#print axioms line
#print axioms general
#print axioms swaps
end
end IrvingLeather.Episodes
