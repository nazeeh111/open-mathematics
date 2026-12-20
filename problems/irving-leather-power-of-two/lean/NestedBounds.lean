import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Telescoping the core-pair costs and iterating their integer lower
bounds. The variables count new partnerships beyond the initial segment.
The general inequality uses the sharper first-stage charge. -/
namespace IrvingLeather.NestedBounds
open Finset
set_option maxHeartbeats 1800000

def count (r : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, r (i+1)
def weight (r : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, (i+1)*r (i+1)
def value (k : ℕ) (r : ℕ → ℕ) (j : ℕ) := k + count r j
def prior (u : ℕ → ℕ) (j : ℕ) := count u (j-1)

theorem telescope (k : ℕ) (r : ℕ → ℕ) {j : ℕ} (pos : 0 < j) :
    weight r j + prior (value k r) j + k = j*value k r j := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  clear pos
  induction b with
  | zero => simp [weight, prior, value, count, add_comm]
  | succ b ih =>
    have h1 : weight r (b+2) = weight r (b+1) + (b+2)*r (b+2) := by
      simp only [weight, sum_range_succ]
    have h2 : prior (value k r) (b+2) =
        prior (value k r) (b+1) + value k r (b+1) := by
      simp [prior,count,sum_range_succ]
    have h3 : value k r (b+2) = value k r (b+1) + r (b+2) := by
      simp [value,count,sum_range_succ,add_assoc]
    rw [h1,h2,h3]
    calc
      _ = (weight r (b+1)+prior (value k r) (b+1)+k) +
          value k r (b+1)+(b+2)*r (b+2) := by ring
      _ = _ := by rw [ih]; simp only [Nat.succ_eq_add_one]; ring

theorem general (k : ℕ) (r : ℕ → ℕ) (j x e o m : ℕ)
    (pos : 0 < j)
    (balance : 2*x+e = 2*k + count r j + o + m)
    (outer : o+j ≤ j*j)
    (mixed : m+r 1 ≤ 2*j*j + 2*weight r j + e) :
    2*x + value k r 1 + 2*prior (value k r) j + j ≤
      (2*j+1)*value k r j + 3*j*j := by
  have one : value k r 1 = k+r 1 := by simp [value,count]
  have h : (2*j+1)*value k r j + 3*j*j =
      2*(weight r j + prior (value k r) j + k) + (k+count r j) + 3*(j*j) := by
    rw [telescope k r pos, ← show value k r j = k+count r j from rfl]
    ring
  rw [one,h]
  rw [mul_assoc 2 j j] at mixed
  omega

theorem swaps (k : ℕ) (r : ℕ → ℕ) (j x o m : ℕ)
    (pos : 0 < j)
    (balance : 2*x = 2*k + count r j + o + m)
    (outer : o+j ≤ j*j)
    (mixed : m ≤ 2*j*j + weight r j + j*o) :
    2*x + prior (value k r) j + j ≤
      (j+1)*value k r j + j*j*j + 2*j*j := by
  have h : (j+1)*value k r j + j*j*j + 2*j*j =
      (weight r j + prior (value k r) j + k) + (k+count r j) + j*(j*j) + 2*(j*j) := by
    rw [telescope k r pos, ← show value k r j = k+count r j from rfl]
    ring
  have q := Nat.mul_le_mul_left j outer
  rw [mul_add] at q
  rw [h]
  rw [mul_assoc 2 j j] at mixed
  omega

theorem first (k : ℕ) (r : ℕ → ℕ) (x e m : ℕ)
    (balance : 2*x+e = 2*k+count r 1 + m)
    (mixed : m ≤ 2+r 1+e) : x ≤ value k r 1 + 1 := by
  simp [value,count] at *
  omega

/-- Use addition before division to compute a nonnegative ceiling. -/
def need (a b d : ℕ) := (a+d-1-b)/d

lemma ceiling (a b d u : ℕ) (positive : 0 < d) (h : a ≤ d*u+b) :
    need a b d ≤ u := by
  unfold need
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul positive,Nat.succ_mul,mul_comm u d]
  omega

def step (pure : Bool) (j x firstPrice past current : ℕ) : ℕ :=
  max current (max (need (2*x+firstPrice+2*past+j) (3*j*j) (2*j+1))
    (if pure then need (2*x+past+j) (j*j*j+2*j*j) (j+1) else 0))

def inequalities (pure : Bool) (j x : ℕ) (v : ℕ → ℕ) : Prop :=
    2*x+v 1+2*prior v j+j ≤ (2*j+1)*v j+3*j*j ∧
    (pure = true → 2*x+prior v j+j ≤ (j+1)*v j+j*j*j+2*j*j)

/-- One trace records the running maximum, its sum and its first
nonempty lower-bound computation. It may start below the true count. -/
def trace (pure : Bool) (x p : ℕ → ℕ) (t : ℕ) : Prop :=
  (1 ≤ t → p 1 ≤ max (p 0) (x 1 - 1)) ∧
  (∀ j, 2 ≤ j → j ≤ t →
    p j ≤ step pure j (x j) (p 1) (prior p j) (p (j-1)))

theorem induction_bound {pure : Bool} {t : ℕ} {x p v : ℕ → ℕ}
    (h : trace pure x p t) (initial : p 0 ≤ v 0)
    (growth : Monotone v)
    (firstBound : 1 ≤ t → x 1 ≤ v 1 + 1)
    (bounds : ∀ j, 2 ≤ j → j ≤ t → inequalities pure j (x j) v) :
    ∀ j, j ≤ t → p j ≤ v j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases a : j = 0
    · subst j; exact initial
    by_cases b : j = 1
    · subst j
      exact (h.1 hj).trans (max_le (initial.trans (growth (by decide))) (by have := firstBound hj; omega))
    have hi : 2 ≤ j := by omega
    have one := ih 1 (by omega) (by omega)
    have sum : prior p j ≤ prior v j := by
      unfold prior count
      apply sum_le_sum
      intro i hi'
      have := mem_range.mp hi'
      exact ih (i+1) (by omega) (by omega)
    obtain ⟨g,s⟩ := bounds j hi hj
    apply (h.2 j hi hj).trans
    unfold step
    refine max_le ((ih (j-1) (by omega) (by omega)).trans (growth (by omega))) (max_le ?_ ?_)
    · apply ceiling _ _ _ _ (by omega)
      omega
    · split
      · rename_i pure'
        apply ceiling _ _ _ _ (by omega)
        have := s pure'
        omega
      · exact Nat.zero_le _

theorem opposite {pure : Bool} {s t core : ℕ} {x y p q u v : ℕ → ℕ}
    (ht : trace pure x p s) (kt : trace pure y q t)
    (a : p 0 ≤ u 0) (b : q 0 ≤ v 0) (f : Monotone u) (g : Monotone v)
    (fx : 1 ≤ s → x 1 ≤ u 1 + 1) (gy : 1 ≤ t → y 1 ≤ v 1 + 1)
    (h : ∀ j, 2 ≤ j → j ≤ s → inequalities pure j (x j) u)
    (k : ∀ j, 2 ≤ j → j ≤ t → inequalities pure j (y j) v)
    (room : u s + v t ≤ core*(core-1)) :
    p s + q t ≤ core*(core-1) :=
  (Nat.add_le_add (induction_bound ht a f fx h s le_rfl)
    (induction_bound kt b g gy k t le_rfl)).trans room

/-- Cost of changing one endpoint by r, with the middle link fixed.
An episode has length at most r, and a return ends at most two. -/
theorem displacement (r add q o mixed excess : ℕ)
    (balance : 2*add + excess = q + o + mixed)
    (edge : o + r ≤ r*r) (cross : mixed ≤ 2*r*r + 2*r*q) :
    2*add + r ≤ (2*r+1)*q + 3*r*r := by
  rw [add_mul,one_mul,mul_assoc 2 r q,mul_assoc 3 r r]
  rw [mul_assoc 2 r r,mul_assoc 2 r q] at cross
  omega

theorem two_sides (r a b x y u v C gap : ℕ)
    (left : 2*a + r ≤ (2*r+1)*u + 3*r*r)
    (right : 2*b + r ≤ (2*r+1)*v + 3*r*r)
    (disjoint : u+v ≤ 2*gap) (hx : x ≤ C+a) (hy : y ≤ C+b) :
    x+y+r ≤ 2*C + 3*r*r + (2*r+1)*gap := by
  have h := Nat.mul_le_mul_left (2*r+1) disjoint
  rw [mul_add, mul_left_comm (2*r+1) 2 gap] at h
  omega

#print axioms displacement
#print axioms two_sides
#print axioms opposite
#print axioms telescope
#print axioms general
#print axioms swaps
#print axioms first
#print axioms induction_bound
end IrvingLeather.NestedBounds
