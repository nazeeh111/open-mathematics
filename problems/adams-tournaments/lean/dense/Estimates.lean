import DenseCuts
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! Finite steps in the level, single-pair and distance arguments. -/
namespace Adam.Dense
open Finset
noncomputable section

variable {n : ℕ}

def cutPair (s : Finset (Fin n)) (i j : Fin n) : ℝ :=
  if i ∈ s ∧ j ∉ s then 1 else 0

/-- Integrating the directed cut inequalities over all positive score levels.
The entries of g can have either sign. Take arc indicator minus cut density. -/
theorem directed_coarea (g : Fin n → Fin n → ℝ)
    (cuts : ∀ s : Finset (Fin n), 0 ≤ ∑ i, ∑ j, g i j * cutPair s i j)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    0 ≤ ∑ i, ∑ j, g i j * max (t i - t j) 0 := by
  classical
  suffices aux : ∀ m : ℕ, ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) →
      (univ.filter fun i => 0 < u i).card ≤ m →
      0 ≤ ∑ i, ∑ j, g i j * max (u i - u j) 0 from
    aux _ t ht le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u hu hm
    let s := univ.filter (fun i => 0 < u i)
    have mem (i : Fin n) : i ∈ s ↔ 0 < u i := by simp [s]
    by_cases h : s.Nonempty
    · obtain ⟨k,hk,hmin⟩ := exists_min_image s u h
      have pk := (mem k).mp hk
      let v := fun i => max (u i - u k) 0
      have hv (i) : 0 ≤ v i := le_max_right _ _
      have sub : (univ.filter fun i => 0 < v i) ⊂ s := by
        constructor
        · intro i hi
          have hvi : 0 < u i - u k := by
            simpa [v] using (mem_filter.mp hi).2
          exact (mem i).mpr (by linarith)
        · intro hs
          have bad := (mem_filter.mp (hs hk)).2
          simp [v] at bad
      have step (i j) :
          max (u i - u j) 0 = max (v i - v j) 0 + u k * cutPair s i j := by
        by_cases hi : i ∈ s
        · have hki := hmin i hi
          have hvi : v i = u i - u k := max_eq_left (by linarith)
          by_cases hj : j ∈ s
          · have hkj := hmin j hj
            have hvj : v j = u j - u k := max_eq_left (by linarith)
            simp [hvi, hvj, cutPair, hj]
          · have zj : u j = 0 := le_antisymm (le_of_not_gt (mt (mem j).mpr hj)) (hu j)
            have hvj : v j = 0 := max_eq_right (by linarith)
            simp only [hvi, hvj, zj, cutPair, if_pos (And.intro hi hj), sub_zero,
              mul_one, max_eq_left (hu i), max_eq_left (sub_nonneg.mpr hki)]
            ring
        · have zi : u i = 0 := le_antisymm (le_of_not_gt (mt (mem i).mpr hi)) (hu i)
          have hvi : v i = 0 := max_eq_right (by linarith)
          simp only [hvi, zi, cutPair, if_neg (show ¬ (i ∈ s ∧ j ∉ s) from fun hh => hi hh.1), mul_zero, add_zero,
            max_eq_right (sub_nonpos.mpr (hu j)), max_eq_right (sub_nonpos.mpr (hv j))]
      have smaller := ih _ (lt_of_lt_of_le (card_lt_card sub) hm) v hv le_rfl
      have split (i j) :
          g i j * max (u i - u j) 0 =
            g i j * max (v i - v j) 0 + u k * (g i j * cutPair s i j) := by
        rw [step]
        ring
      simp only [split, sum_add_distrib, ← mul_sum]
      exact add_nonneg smaller (mul_nonneg pk.le (cuts s))
    · have zero (i) : u i = 0 :=
        le_antisymm (le_of_not_gt (fun hi => h ⟨i,(mem i).mpr hi⟩)) (hu i)
      simp [zero]

/-- The signs in the linearized row and column equations at a skew matrix. -/
theorem skew_linearization {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : V →ₗ[ℝ] V) (p : V) :
    (-p - K p) + K (p - K p) = -(p + K (K p)) ∧
      (p - K p) - K (-p - K p) = p + K (K p) := by
  simp only [map_sub, map_neg]
  constructor <;> abel

/-- The normalized lower bound for the single-pair derivative. -/
theorem single_pair_constant (a x y : ℝ)
    (ha : 1 - (2/3:ℝ)^3 / (1-(2/3:ℝ)^4) ≤ a)
    (hx : -((2/3:ℝ)^4 / ((1-(2/3:ℝ)^2)*(1-(2/3:ℝ)^4))) ≤ x)
    (hy : y ≤ (2/3:ℝ)^4 / ((1-(2/3:ℝ)^2)*(1-(2/3:ℝ)^4))) :
    244/325 ≤ 4*a + 2*(x-y) := by
  norm_num at ha hx hy
  linarith

/-- Prefix k has labels 0,...,k. -/
def crossing (k : ℕ) (e : Fin n × Fin n) : ℕ :=
  if e.2.val ≤ k ∧ k < e.1.val then 1 else 0

theorem edge_span (e : Fin n × Fin n) :
    (∑ k ∈ range n, crossing k e) = e.1.val - e.2.val := by
  have h : (range n).filter (fun k => e.2.val ≤ k ∧ k < e.1.val) =
      Ico e.2.val e.1.val := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    have := e.1.isLt
    omega
  simp only [crossing, ← sum_filter, h, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

theorem span_identity (F : Finset (Fin n × Fin n)) :
    (∑ k ∈ range n, ∑ e ∈ F, crossing k e) =
      ∑ e ∈ F, (e.1.val - e.2.val) := by
  rw [sum_comm]
  exact sum_congr rfl fun e _ => edge_span e

/-- A finite version of the backward-span step. F consists of backward arcs
of an arbitrary order. The threshold d can be chosen at any scale. -/
theorem distance_bound (F : Finset (Fin n × Fin n)) (d : ℕ)
    (back : ∀ e ∈ F, e.2.val < e.1.val) :
    d * F.card ≤ n*d*d + ∑ k ∈ range n, ∑ e ∈ F, crossing k e := by
  classical
  let s := F.filter fun e => e.1.val - e.2.val < d
  have bound : s.card ≤ n*d := by
    let f := fun e : Fin n × Fin n => (e.1.val, e.1.val - e.2.val)
    let dest : Finset (ℕ × ℕ) := (range n) ×ˢ (range d)
    have hm : Set.MapsTo f s dest := by
      intro e he
      change (e.1.val, e.1.val - e.2.val) ∈ ((range n) ×ˢ (range d) : Finset (ℕ × ℕ))
      exact mem_product.mpr ⟨mem_range.mpr e.1.isLt, mem_range.mpr (mem_filter.mp he).2⟩
    have hi : Set.InjOn f s := by
      intro x hx y hy he
      have h₁ := back x (mem_filter.mp hx).1
      have h₂ := back y (mem_filter.mp hy).1
      have eq₁ : x.1.val = y.1.val := congrArg Prod.fst he
      have eq₂ : x.1.val - x.2.val = y.1.val - y.2.val := congrArg Prod.snd he
      exact Prod.ext (Fin.ext eq₁) (Fin.ext (by omega))
    simpa [dest] using card_le_card_of_injOn f hm hi
  rw [span_identity]
  calc
    _ = ∑ _e ∈ F, d := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ F, ((if e.1.val - e.2.val < d then d else 0) +
        (e.1.val - e.2.val)) := by
      apply sum_le_sum
      intro e _
      split <;> omega
    _ = s.card*d + ∑ e ∈ F, (e.1.val - e.2.val) := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, s]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right d bound) _

end
end Adam.Dense
