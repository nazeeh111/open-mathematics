import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Injectivity of all initial-row, consecutive-column signed binary minors. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1400000

namespace Minor

variable {K : Type} [Field K] (δ : ℕ → K)

/-- The sign used when a column has a final one and its row a final zero
can be replaced by an arbitrary nonzero weight depending on the higher
row bits. In the application the weight is minus one to the bit count. -/
def coeff (s h : ℕ) : K :=
  if z : h = 0 then (if s = 0 then 1 else 0)
  else if h % 2 = 0 then
    if s % 2 = 0 then coeff (s / 2) (h / 2) else 0
  else if s % 2 = 0 then δ (s / 2) * coeff (s / 2) (h / 2)
  else coeff (s / 2) (h / 2)
termination_by h
decreasing_by all_goals omega

@[simp] theorem even_even (s h : ℕ) : coeff δ (2*s) (2*h) = coeff δ s h := by
  by_cases e : h = 0
  · subst h
    simp only [Nat.mul_zero]
    have base (l : ℕ) : coeff δ l 0 = (if l = 0 then 1 else 0) := by rw [coeff]; simp
    rw [base,base]
    simp
  rw [coeff]
  simp [e]

@[simp] theorem odd_even (s h : ℕ) : coeff δ (2*s+1) (2*h) = 0 := by
  rw [coeff]
  by_cases z : 2*h = 0
  · simp [z]
  simp [z,show h ≠ 0 by omega,show (2*s+1)%2 = 1 by omega]

@[simp] theorem odd_odd (s h : ℕ) : coeff δ (2*s+1) (2*h+1) = coeff δ s h := by
  rw [coeff]
  simp [show (2*h+1)%2 = 1 by omega,show (2*s+1)%2 = 1 by omega,
    show (2*h+1)/2 = h by omega, show (2*s+1)/2 = s by omega]

@[simp] theorem even_odd (s h : ℕ) : coeff δ (2*s) (2*h+1) = δ s * coeff δ s h := by
  rw [coeff]
  simp [show (2*h+1)%2 = 1 by omega,show (2*h+1)/2 = h by omega]

theorem initial (nz : ∀ s, δ s ≠ 0) (h : ℕ) : coeff δ 0 h ≠ 0 := by
  induction h using Nat.strong_induction_on with
  | h k ih =>
    rw [coeff]
    by_cases z : k = 0
    · simp [z]
    have r := ih (k/2) (by omega)
    by_cases b : k%2 = 0 <;> simp [z,b,nz 0,r]

/-- Split a consecutive interval of columns by parity. -/
theorem pair_sum (f : ℕ → K) (a b : ℕ) :
    ∑ h ∈ Ico a b, f h =
      (∑ t ∈ Ico ((a+1)/2) ((b+1)/2), f (2*t)) +
      (∑ t ∈ Ico (a/2) (b/2), f (2*t+1)) := by
  rw [← sum_filter_add_sum_filter_not (Ico a b) (fun h => h%2 = 0)]
  congr 1
  · symm
    refine sum_bij (fun t _ => 2*t) ?_ ?_ ?_ (by intros; rfl)
    · intro i hi
      obtain ⟨lo,up⟩ := mem_Ico.mp hi
      simp only [mem_filter,mem_Ico]
      omega
    · intro i _ j _ eq
      dsimp only at eq
      omega
    · intro i hi
      simp only [mem_Ico,mem_filter] at *
      exact ⟨i/2,by omega,by omega⟩
  · symm
    refine sum_bij (fun t _ => 2*t+1) ?_ ?_ ?_ (by intros; rfl)
    · intro i hi
      obtain ⟨lo,up⟩ := mem_Ico.mp hi
      simp only [mem_filter,mem_Ico]
      omega
    · intro i _ j _ eq
      dsimp only at eq
      omega
    · intro i hi
      simp only [mem_Ico,mem_filter] at *
      exact ⟨i/2,by omega,by omega⟩

def row (s a b : ℕ) (w : ℕ → K) := ∑ h ∈ Ico a b, coeff δ s h * w h

theorem rows (s a b : ℕ) (w : ℕ → K) :
    row δ (2*s) a b w = row δ s ((a+1)/2) ((b+1)/2) (fun i => w (2*i)) +
      δ s * row δ s (a/2) (b/2) (fun i => w (2*i+1)) ∧
    row δ (2*s+1) a b w = row δ s (a/2) (b/2) (fun i => w (2*i+1)) := by
  constructor <;> unfold row <;> rw [pair_sum] <;> simp [mul_sum,mul_assoc]

/-- Orthogonality to the first b-a rows forces every coefficient on
the consecutive interval [a,b) to vanish. The scalars can lie in
any field, including characteristic two. -/
theorem consecutive (nz : ∀ s, δ s ≠ 0) (a b : ℕ) (w : ℕ → K) (ab : a ≤ b)
    (eq : ∀ s, s < b-a → row δ s a b w = 0) :
    ∀ i, a ≤ i → i < b → w i = 0 := by
  suffices aux : ∀ k : ℕ, ∀ u v : ℕ, u ≤ v → v-u ≤ k →
      ∀ f : ℕ → K, (∀ s, s < v-u → row δ s u v f = 0) →
      ∀ i, u ≤ i → i < v → f i = 0 from aux (b-a) a b ab le_rfl w eq
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u v le kn f van
    by_cases short : v-u ≤ 1
    · intro i low high
      have one : v = u+1 := by omega
      have singleton : Ico u v = {u} := by
        ext t
        simp only [mem_Ico,mem_singleton]
        omega
      have here := van 0 (by omega)
      rw [row,singleton,sum_singleton] at here
      rw [show i = u by omega]
      exact (mul_eq_zero.mp here).resolve_left (initial δ nz u)
    let a₀ := (u+1)/2
    let b₀ := (v+1)/2
    let a₁ := u/2
    let b₁ := v/2
    let f₀ := fun t => f (2*t)
    let f₁ := fun t => f (2*t+1)
    have ev (s : ℕ) (lt : 2*s < v-u) :
        row δ s a₀ b₀ f₀ + δ s * row δ s a₁ b₁ f₁ = 0 :=
      (rows δ s u v f).1.symm.trans (van _ lt)
    have od (s : ℕ) (lt : 2*s+1 < v-u) : row δ s a₁ b₁ f₁ = 0 :=
      (rows δ s u v f).2.symm.trans (van _ lt)
    have pair : (∀ t, a₀ ≤ t → t < b₀ → f₀ t = 0) ∧
        (∀ t, a₁ ≤ t → t < b₁ → f₁ t = 0) := by
      have e : (∀ s, s < b₀-a₀ → row δ s a₀ b₀ f₀ = 0) →
          ∀ t, a₀ ≤ t → t < b₀ → f₀ t = 0 :=
        ih (b₀-a₀) (by unfold b₀ a₀; omega) _ _ (by unfold b₀ a₀; omega) le_rfl f₀
      have o : (∀ s, s < b₁-a₁ → row δ s a₁ b₁ f₁ = 0) →
          ∀ t, a₁ ≤ t → t < b₁ → f₁ t = 0 :=
        ih (b₁-a₁) (by unfold b₁ a₁; omega) _ _ (by unfold b₁ a₁; omega) le_rfl f₁
      by_cases more : b₁-a₁ ≤ b₀-a₀
      · have z : ∀ t, a₁ ≤ t → t < b₁ → f₁ t = 0 := o (fun s hs =>
          od s (by dsimp [b₀,a₀,b₁,a₁] at more hs; omega))
        refine ⟨e ?_,z⟩
        intro s hs
        have y : row δ s a₁ b₁ f₁ = 0 := by
          apply sum_eq_zero
          intro t ht
          rw [z t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2,mul_zero]
        have p := ev s (by dsimp [a₀,b₀] at hs; omega)
        rwa [y,mul_zero,add_zero] at p
      · have z : ∀ t, a₀ ≤ t → t < b₀ → f₀ t = 0 := by
          apply e
          intro s hs
          have l : 2*s+1 < v-u := by dsimp [a₀,b₀,a₁,b₁] at more hs; omega
          have p := ev s (by omega)
          rwa [od s l,mul_zero,add_zero] at p
        refine ⟨z,o ?_⟩
        intro s hs
        have y : row δ s a₀ b₀ f₀ = 0 := by
          apply sum_eq_zero
          intro t ht
          rw [z t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2,mul_zero]
        have p := ev s (by dsimp [a₁,b₁] at hs; omega)
        rw [y,zero_add] at p
        exact (mul_eq_zero.mp p).resolve_left (nz s)
    intro i low high
    by_cases even : i%2=0
    · have p := pair.1 (i/2) (by unfold a₀; omega) (by unfold b₀; omega)
      dsimp only [f₀] at p
      rwa [show 2*(i/2)=i by omega] at p
    · have p := pair.2 (i/2) (by unfold a₁; omega) (by unfold b₁; omega)
      dsimp only [f₁] at p
      rwa [show 2*(i/2)+1=i by omega] at p

def digitCount (h : ℕ) : ℕ :=
  if h = 0 then 0 else h%2 + digitCount (h/2)
termination_by h
decreasing_by omega

/-- Specialization used for the anticommuting matrix products. -/
theorem signed_interval (a b : ℕ) (w : ℕ → K) (ab : a ≤ b)
    (eq : ∀ s, s < b-a → row (fun i => (-1:K)^digitCount i) s a b w = 0) :
    ∀ i, a ≤ i → i < b → w i = 0 :=
  consecutive _ (fun _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) a b w ab eq

end Minor

end Direct.First
