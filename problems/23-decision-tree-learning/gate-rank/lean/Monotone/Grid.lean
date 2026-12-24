import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A covering test on a grid of interchangeable blocks.
The weights can be any nonnegative integers. -/

namespace CubeTree.Grid
open Finset
variable {I : Type} [DecidableEq I]

/-- Row i and column j are the interior indices of patterns
certifying the roundings down and up, respectively. -/
theorem cross (s : Finset I) (w : I → ℕ) (row col : I → Finset I)
    (M B : ℕ) (small : ∀ i ∈ s, w i ≤ M)
    (rows : ∀ i ∈ s, ∑ j ∈ row i, w j ≤ B)
    (cols : ∀ j ∈ s, ∑ i ∈ col j, w i ≤ B)
    (cover : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → j ∈ row i ∨ i ∈ col j) :
    ∑ i ∈ s, w i ≤ M + 2*B := by
  let T := ∑ i ∈ s, w i
  let part (a : I → Finset I) (i j : I) := if j ∈ a i then w i * w j else 0
  have bound (a : I → Finset I) (h : ∀ i ∈ s, ∑ j ∈ a i, w j ≤ B) :
      ∑ i ∈ s, ∑ j ∈ s, part a i j ≤ T*B := by
    dsimp only [T]
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    dsimp only [part]
    rw [← sum_filter, ← mul_sum]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (h i hi))
    exact sum_le_sum_of_subset (fun _ v => (mem_filter.mp v).2)
  have off (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) :
      w i * w j ≤ (if j = i then w i * M else 0) + part row i j + part col j i := by
    by_cases e : j = i
    · subst j
      have p := Nat.mul_le_mul_left (w i) (small i hi)
      rw [if_pos rfl]
      omega
    rcases cover i hi j hj (Ne.symm e) with hr | hc
    · rw [show part row i j = w i * w j from if_pos hr]; omega
    · rw [show part col j i = w j * w i from if_pos hc, Nat.mul_comm (w j)]; omega
  have expand : T*T ≤ T*M + T*B + T*B := by
    calc
      T*T = ∑ i ∈ s, ∑ j ∈ s, w i * w j := by simp [← mul_sum, ← sum_mul, T]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s,
          ((if j = i then w i * M else 0) + part row i j + part col j i) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => off i hi j hj
      _ = T*M + (∑ i ∈ s, ∑ j ∈ s, part row i j) +
          ∑ j ∈ s, ∑ i ∈ s, part col j i := by
        simp only [sum_add_distrib]
        congr 1
        · congr 1
          dsimp [T]
          rw [sum_mul]
          refine sum_congr rfl fun i hi => ?_
          simp [hi]
        · exact sum_comm
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left (bound row rows) _) (bound col cols)
  change T ≤ _
  by_cases e : T = 0
  · omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero e)
  exact expand.trans (le_of_eq (by ring))

variable [Fintype I]
def interior (m x : I → ℕ) := univ.filter fun i => 0 < x i ∧ x i < m i

def Hole (m : I → ℕ) (P N : Set (I → ℕ)) (x : I → ℕ) : Prop :=
  x ≤ m ∧ (∀ p ∈ P, ¬ p ≤ x) ∧ (∀ q ∈ N, ¬ x ≤ q)

variable {m : I → ℕ} {P N : Set (I → ℕ)} {x : I → ℕ}

lemma round_exits
    (least : ∀ y, Hole m P N y → (interior m x).card ≤ (interior m y).card)
    {i : I} (hi : i ∈ interior m x) (v : ℕ) (out : v = 0 ∨ v = m i) :
    ¬ Hole m P N (Function.update x i v) := by
  intro h
  have sub : interior m (Function.update x i v) ⊆ (interior m x).erase i := by
    intro j hj
    have e := (mem_filter.mp hj).2
    by_cases eq : j = i
    · subst j
      simp only [Function.update_self] at e
      omega
    rw [Function.update_of_ne eq] at e
    exact mem_erase.mpr ⟨eq,mem_filter.mpr ⟨mem_univ _, e⟩⟩
  have less := card_erase_lt_of_mem hi
  have lb := least _ h
  have ub := card_le_card sub
  omega

/-- A minimum-interior hole forces opposite patterns on both boundary faces. -/
theorem neighbors (hx : Hole m P N x)
    (least : ∀ y, Hole m P N y → (interior m x).card ≤ (interior m y).card)
    {i : I} (hi : i ∈ interior m x) :
    (∃ q ∈ N, Function.update x i 0 ≤ q) ∧
    (∃ p ∈ P, p ≤ Function.update x i (m i)) := by
  have down : Function.update x i 0 ≤ x := by
    intro j
    by_cases eq : j = i
    · subst j; simp
    rw [Function.update_of_ne eq]
  have up : x ≤ Function.update x i (m i) := by
    intro j
    by_cases eq : j = i
    · subst j; simpa using hx.1 i
    rw [Function.update_of_ne eq]
  have top : Function.update x i (m i) ≤ m := by
    intro j
    by_cases eq : j = i
    · subst j; simp
    rw [Function.update_of_ne eq]
    exact hx.1 j
  constructor
  · by_contra! no
    apply round_exits least hi 0 (.inl rfl)
    exact ⟨down.trans hx.1,fun p hp h => hx.2.1 p hp (h.trans down),no⟩
  · by_contra! no
    apply round_exits least hi (m i) (.inr rfl)
    exact ⟨top,no,fun q hq h => hx.2.2 q hq (up.trans h)⟩

lemma payer {i j : I} (hi : i ∈ interior m x) (hj : j ∈ interior m x)
    (ne : i ≠ j) {p q : I → ℕ} (apart : ¬ p ≤ q)
    (down : Function.update x i 0 ≤ q) (up : p ≤ Function.update x j (m j)) :
    j ∈ interior m q ∨ i ∈ interior m p := by
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  have low : x j ≤ q j := by simpa [Ne.symm ne] using down j
  have high : p i ≤ x i := by simpa [ne] using up i
  by_cases h : m j ≤ q j
  · right
    have pos : 0 < p i := by
      apply Nat.pos_of_ne_zero
      intro z
      apply apart
      intro k
      by_cases ki : k = i
      · subst k; rw [z]; exact Nat.zero_le _
      by_cases kj : k = j
      · subst k; simpa using (le_trans (up j) (by simpa using h))
      exact le_trans (by simpa [kj] using up k : p k ≤ x k)
        (by simpa [ki] using down k)
    exact mem_filter.mpr ⟨mem_univ _,pos,high.trans_lt a.2⟩
  exact Or.inl (mem_filter.mpr ⟨mem_univ _,b.1.trans_le low,lt_of_not_ge h⟩)

/-- Lifting the budget from the listed patterns to a missing one. -/
theorem charge (hx : Hole m P N x)
    (least : ∀ y, Hole m P N y → (interior m x).card ≤ (interior m y).card)
    (apart : ∀ p ∈ P, ∀ q ∈ N, ¬ p ≤ q)
    (w : I → ℕ) (M B : ℕ) (small : ∀ i, w i ≤ M)
    (left : ∀ p ∈ P, ∑ i ∈ interior m p, w i ≤ B)
    (right : ∀ q ∈ N, ∑ j ∈ interior m q, w j ≤ B) :
    ∑ i ∈ interior m x, w i ≤ M + 2*B := by
  classical
  have atRow (i : I) : ∃ q, i ∈ interior m x → q ∈ N ∧ Function.update x i 0 ≤ q := by
    by_cases hi : i ∈ interior m x
    · obtain ⟨q,e,h⟩ := (neighbors hx least hi).1
      exact ⟨q,fun _ => ⟨e,h⟩⟩
    exact ⟨x,fun h => (hi h).elim⟩
  have atCol (j : I) : ∃ p, j ∈ interior m x → p ∈ P ∧ p ≤ Function.update x j (m j) := by
    by_cases hj : j ∈ interior m x
    · obtain ⟨p,e,h⟩ := (neighbors hx least hj).2
      exact ⟨p,fun _ => ⟨e,h⟩⟩
    exact ⟨x,fun h => (hj h).elim⟩
  choose row hr using atRow
  choose col hc using atCol
  refine cross _ w (fun i => interior m (row i)) (fun j => interior m (col j))
    M B (fun i _ => small i) (fun i hi => right _ (hr i hi).1)
    (fun j hj => left _ (hc j hj).1) ?_
  intro i hi j hj ne
  exact payer hi hj ne (apart _ (hc j hj).1 _ (hr i hi).1) (hr i hi).2 (hc j hj).2

omit [DecidableEq I] in
theorem minimum (has : ∃ x, Hole m P N x) :
    ∃ x, Hole m P N x ∧
      ∀ y, Hole m P N y → (interior m x).card ≤ (interior m y).card := by
  classical
  have a : ∃ k : ℕ, ∃ x, Hole m P N x ∧ (interior m x).card = k := by
    obtain ⟨y,h⟩ := has
    exact ⟨_,y,h,rfl⟩
  obtain ⟨y,h,e⟩ := Nat.find_spec a
  refine ⟨y,h,fun z hz => ?_⟩
  rw [e]
  exact Nat.find_min' a ⟨z,hz,rfl⟩


end CubeTree.Grid
