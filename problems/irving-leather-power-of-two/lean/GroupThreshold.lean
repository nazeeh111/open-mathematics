import SmallCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Threshold counts on the original finite model with strict rankings.
The hypotheses concern only the orders of the groups, not the orders inside them. -/

namespace IrvingLeather.GroupOrder
open StableMarriage Finset

variable {n m : ℕ}

def mass (a : Fin n → Fin m) (i : Fin m) : ℕ :=
  ∑ u, if a u = i then 1 else 0

def high (a : Fin n → Fin m) (l : Fin n → ℕ) (i : Fin m) (t : ℕ) : ℕ :=
  ∑ u, if a u = i ∧ t ≤ l u then 1 else 0

def low (a : Fin n → Fin m) (l : Fin n → ℕ) (i : Fin m) (t : ℕ) : ℕ :=
  ∑ u, if a u = i ∧ l u < t then 1 else 0

lemma total (a : Fin n → Fin m) (l : Fin n → ℕ) (i : Fin m) (t : ℕ) :
    low a l i t + high a l i t = mass a i := by
  unfold low high mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases h : a u = i <;> by_cases g : t ≤ l u
  · simp [h,g,not_lt.mpr g]
  · simp [h,g,lt_of_not_ge g]
  · simp [h]
  · simp [h]

lemma high_total (a : Fin n → Fin m) (l : Fin n → ℕ) (t : ℕ) :
    ∑ i, high a l i t = ∑ u, if t ≤ l u then 1 else 0 := by
  unfold high
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  by_cases h : t ≤ l u <;> simp [h]

lemma transport (a b : Fin n → Fin m) (l : Fin n → ℕ)
    (p : Equiv.Perm (Fin m)) (t : ℕ)
    (h : ∀ i, high a l i t ≤ high b l (p i) t) (i : Fin m) :
    high a l i t = high b l (p i) t := by
  have eq : ∑ j, high a l j t = ∑ j, high b l (p j) t := by
    rw [Equiv.sum_comp p (fun j => high b l j t),high_total,high_total]
  exact (sum_eq_sum_iff_of_le (fun j _ => h j)).mp eq i (mem_univ _)

structure Schedule (p : Profile n) (m : ℕ) where
  a : Fin n → Fin m
  b : Fin n → Fin m
  pos : Fin m → Fin m → ℕ
  round : ℕ → Equiv.Perm (Fin m)
  size : ℕ
  rowSize : ∀ i, mass a i = size
  colSize : ∀ j, mass b j = size
  atTime : ∀ t, t < m → ∀ i j, (round t i = j ↔ pos i j = t)
  earlier : ∀ u v w, pos (a u) (b v) < pos (a u) (b w) → p.manRank u v < p.manRank u w
  later : ∀ v u w, pos (a w) (b v) < pos (a u) (b v) → p.womanRank v u < p.womanRank v w

variable {p : Profile n} (S : Schedule p m) (μ : Matching n)
def level (u : Fin n) := S.pos (S.a u) (S.b (μ u))
def partnerGroup (u : Fin n) := S.b (μ u)
def amount (t : ℕ) (i : Fin m) := high S.a (level S μ) i t

lemma col_mass (i : Fin m) : mass (partnerGroup S μ) i = S.size := by
  unfold mass partnerGroup
  rw [Equiv.sum_comp μ (fun v => if S.b v = i then (1:ℕ) else 0)]
  exact S.colSize i

lemma exclude (st : IsStable p μ) {u w : Fin n} {t : ℕ}
    (rt : t < m) (edge : S.round t (S.a u) = partnerGroup S μ w)
    (worse : t < level S μ u) : t ≤ level S μ w := by
  by_contra below
  have atpos : S.pos (S.a u) (S.b (μ w)) = t := (S.atTime t rt _ _).mp edge
  have man := S.earlier u (μ w) (μ u) (by rw [atpos]; exact worse)
  apply st u (μ w)
  refine ⟨?_,man,?_⟩
  · intro h
    rw [h] at man
    exact lt_irrefl _ man
  · rw [μ.symm_apply_apply]
    apply S.later
    rw [atpos]
    exact lt_of_not_ge below

lemma before_le (st : IsStable p μ) (t : ℕ) (rt : t < m) (i : Fin m) :
    amount S μ (t+1) i ≤ high (partnerGroup S μ) (level S μ) (S.round t i) (t+1) := by
  by_cases h : ∃ u, S.a u = i ∧ t < level S μ u
  · obtain ⟨u,hu,worse⟩ := h
    have bound : low (partnerGroup S μ) (level S μ) (S.round t i) (t+1) ≤
        low S.a (level S μ) i (t+1) := by
      apply sum_le_sum
      intro w _
      split
      · next e =>
          have hi := exclude S μ st rt (u := u) (w := w) (by rw [hu,e.1]) worse
          have same : level S μ w = t := by omega
          have hw := (S.atTime t rt (S.a w) (partnerGroup S μ w)).mpr same
          have wi : S.a w = i := (S.round t).injective (hw.trans e.1)
          rw [if_pos ⟨wi,e.2⟩]
      · exact Nat.zero_le _
    have one := total S.a (level S μ) i (t+1)
    have two := total (partnerGroup S μ) (level S μ) (S.round t i) (t+1)
    rw [S.rowSize] at one
    rw [col_mass] at two
    unfold amount
    omega
  · unfold amount high
    apply sum_le_sum
    intro u _
    split
    · next e => exact False.elim (h ⟨u,e.1,e.2⟩)
    · exact Nat.zero_le _

lemma after_le (st : IsStable p μ) (t : ℕ) (rt : t < m) (i : Fin m) :
    amount S μ t i ≤ high (partnerGroup S μ) (level S μ) (S.round t i) t := by
  by_cases h : ∃ w, partnerGroup S μ w = S.round t i ∧ level S μ w < t
  · obtain ⟨w,hw,hworse⟩ := h
    unfold amount high
    apply sum_le_sum
    intro u _
    split
    · next e =>
        have ub : level S μ u ≤ t := by
          by_contra bad
          exact (not_le_of_gt hworse)
            (exclude S μ st rt (u := u) (w := w) (by rw [e.1,hw]) (lt_of_not_ge bad))
        have l := le_antisymm ub e.2
        have xu := (S.atTime t rt (S.a u) (partnerGroup S μ u)).mpr l
        rw [e.1] at xu
        rw [if_pos ⟨xu.symm,e.2⟩]
    · exact Nat.zero_le _
  · have z : low (partnerGroup S μ) (level S μ) (S.round t i) t = 0 := by
      apply sum_eq_zero
      intro w _
      exact if_neg (fun e => h ⟨w,e⟩)
    have one := total S.a (level S μ) i t
    have two := total (partnerGroup S μ) (level S μ) (S.round t i) t
    rw [S.rowSize] at one
    rw [col_mass] at two
    unfold amount
    omega

theorem thresholds (st : IsStable p μ) (t : ℕ) (rt : t+1 < m) (i : Fin m) :
    high (partnerGroup S μ) (level S μ) (S.round t i) (t+1) = amount S μ (t+1) i ∧
    amount S μ (t+1) i = high (partnerGroup S μ) (level S μ) (S.round (t+1) i) (t+1) :=
  ⟨(transport _ _ _ _ _ (before_le S μ st t (by omega)) i).symm,
   transport _ _ _ _ _ (after_le S μ st (t+1) rt) i⟩

theorem forced (st : IsStable p μ) (t : ℕ) (rt : t < m) (i : Fin m)
    (pos : 0 < amount S μ (t+1) i) : amount S μ t i = S.size := by
  obtain ⟨u,hu,h⟩ : ∃ u, S.a u = i ∧ t < level S μ u := by
    by_contra no
    have z : amount S μ (t+1) i = 0 := by
      unfold amount high
      apply sum_eq_zero
      intro u _
      exact if_neg (fun e => no ⟨u,e⟩)
    omega
  have empty : low (partnerGroup S μ) (level S μ) (S.round t i) t = 0 := by
    apply sum_eq_zero
    intro w _
    apply if_neg
    intro e
    have le := exclude S μ st rt (u := u) (w := w) (by rw [hu,e.1]) h
    exact (not_le_of_gt e.2) le
  have two := total (partnerGroup S μ) (level S μ) (S.round t i) t
  rw [empty, zero_add, col_mass] at two
  exact (transport _ _ _ _ _ (after_le S μ st t rt) i).trans two

theorem paired (st : IsStable p μ) (t : ℕ) (rt : t+1 < m) (i j : Fin m)
    (link : S.round t i = S.round (t+1) j) :
    amount S μ (t+1) i = amount S μ (t+1) j := by
  rw [← (thresholds S μ st t rt i).1,link,(thresholds S μ st t rt j).2]

#print axioms paired
#print axioms thresholds
#print axioms forced
end IrvingLeather.GroupOrder
