import GridRows

/-! Floor differences for two directions of the array. The only
assumptions in the arithmetic are on natural numbers. -/

namespace PalletLoading.Staggered
open Finset

variable {a b d m q s t i j u w K : ℕ}

def loadAt (m q j : ℕ) : ℕ := m/q + if j < m%q then 1 else 0

theorem load_sum (m : ℕ) (hq : 0<q) :
    total q (loadAt m q) = m := by
  have h : (range q).filter (fun j => j < m%q) = range (m%q) := by
    ext j
    simp only [mem_filter,mem_range]
    have := Nat.mod_lt m hq
    omega
  unfold total loadAt
  rw [sum_add_distrib,← sum_filter,h,sum_const,sum_const]
  simp only [card_range,smul_eq_mul,mul_one]
  exact Nat.div_add_mod m q

theorem load_pos (h : q ≤ m) (hq : 0<q) (j : ℕ) :
    1 ≤ loadAt m q j := by
  have l : 1 ≤ m/q := (Nat.le_div_iff_mul_le hq).2 (by simpa)
  unfold loadAt
  omega

theorem load_le (h : m ≤ q*K) (hq : 0<q) (j : ℕ) :
    loadAt m q j ≤ K := by
  have e := Nat.div_add_mod m q
  unfold loadAt
  split_ifs with hj
  · by_contra! bad
    have u := Nat.mul_le_mul_left q (show K ≤ m/q by omega)
    omega
  · by_contra! bad
    have u := Nat.mul_le_mul_left q (show K+1 ≤ m/q by omega)
    rw [Nat.mul_succ] at u
    omega

theorem load_dec (m q j : ℕ) : loadAt m q (j+1) ≤ loadAt m q j := by
  unfold loadAt
  split_ifs <;> omega

/-- Increment of a floor function. The inequalities are strict. -/
theorem delta_bounds {x y : ℕ} (hp : 0<s) (le : x≤y) :
    (y/s-x/s)*s < (y-x)+s ∧ (y-x)<(y/s-x/s)*s+s := by
  have a := Nat.div_mul_le_self x s
  have b := Nat.div_mul_le_self y s
  have c := (Nat.div_lt_iff_lt_mul hp).1 (Nat.lt_succ_self (x/s))
  have d := (Nat.div_lt_iff_lt_mul hp).1 (Nat.lt_succ_self (y/s))
  rw [Nat.succ_mul] at c d
  rw [Nat.sub_mul]
  omega

theorem compare_delta {x y z v : ℕ} (hp : 0<s) (l : x≤y) (r : z≤v)
    (extra : y-x+s ≤ v-z) : y/s-x/s ≤ v/s-z/s := by
  have a := (delta_bounds hp l).1
  have b := (delta_bounds hp r).2
  by_contra! bad
  have u := Nat.mul_le_mul_right s (show v/s-z/s+1≤y/s-x/s by omega)
  rw [Nat.succ_mul] at u
  omega

def demands (a m q j : ℕ) := loadAt m q j*a+1

theorem demands_sum (hq : 0<q) (eq : s*t=m*a+q) :
    total q (demands a m q) = s*t := by
  unfold total demands
  rw [sum_add_distrib,← sum_mul,sum_const,card_range,smul_eq_mul,mul_one]
  have z := load_sum m hq
  unfold total loadAt at z
  unfold loadAt
  rw [z,eq]

/-- Segment with nonincreasing requirements. -/
structure Segment (s t q : ℕ) (A : ℕ → ℕ) : Prop where
  pos : 0<s
  amount : total q A=s*t
  minimum : ∀ j, j<q → s≤A j
  down : ∀ j, j+1<q → A (j+1)≤A j

variable {A : ℕ → ℕ}

def field (s : ℕ) (A : ℕ → ℕ) (i j : ℕ) := i*(total j A)/s

def rise (s : ℕ) (A : ℕ → ℕ) (i j : ℕ) :=
  field s A (i+1) j - field s A i j

def run (s : ℕ) (A : ℕ → ℕ) (i j : ℕ) :=
  field s A i (j+1) - field s A i j

theorem total_step (A : ℕ → ℕ) (j : ℕ) :
    total (j+1) A = total j A + A j := sum_range_succ _ _

theorem rise_zero (s i : ℕ) (A : ℕ → ℕ) : rise s A i 0=0 := by
  simp [rise,field,total]

theorem Segment.last (r : Segment s t q A) (i : ℕ) :
    rise s A i q=t := by
  have k (u : ℕ) : field s A u q = u*t := by
    unfold field
    rw [r.amount,show u*(s*t)=(u*t)*s by ring,Nat.mul_div_cancel _ r.pos]
  rw [rise,k,k,Nat.succ_mul,Nat.add_sub_cancel_left]

theorem Segment.steps (r : Segment s t q A) (hj : j<q) (i k : ℕ) :
    rise s A i j ≤ rise s A k (j+1) := by
  unfold rise field
  apply compare_delta r.pos (Nat.mul_le_mul_right _ (Nat.le_succ i))
    (Nat.mul_le_mul_right _ (Nat.le_succ k))
  have := r.minimum j hj
  rw [Nat.succ_mul,Nat.succ_mul,total_step]
  omega

theorem Segment.right_bound (r : Segment s t q A) (hj : j≤q) (i : ℕ) :
    rise s A i j ≤ t := by
  have mono : ∀ k, j≤k → k≤q → rise s A i j ≤ rise s A i k := by
    intro k lo hi
    induction k with
    | zero =>
      have : j=0 := by omega
      rw [this]
    | succ k ih =>
      by_cases e : j=k+1
      · rw [e]
      exact le_trans (ih (by omega) (by omega)) (r.steps (by omega) i i)
  simpa only [r.last] using mono q hj (le_refl q)

theorem Segment.shift (r : Segment s t q A) (hj : j+1<q) (i : ℕ) :
    run s A i (j+1) ≤ run s A (i+1) j := by
  unfold run field
  have monotone (u h : ℕ) : u*total h A ≤ u*total (h+1) A := by
    rw [total_step]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  apply compare_delta r.pos (monotone _ _) (monotone _ _)
  have f := Nat.mul_le_mul_left i (r.down _ hj)
  have g := r.minimum j (by omega)
  rw [total_step A (j+1),total_step A j]
  rw [Nat.mul_add i _ (A (j+1)),Nat.mul_add (i+1) _ (A j),Nat.succ_mul i (A j)]
  omega

theorem balance (s : ℕ) (A : ℕ → ℕ) (i j : ℕ) :
    run s A (i+1) j + rise s A i j = run s A i j + rise s A i (j+1) := by
  have h (k u : ℕ) : field s A u k ≤ field s A (u+1) k :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have v (k u : ℕ) : field s A u k ≤ field s A u (k+1) := by
    unfold field
    rw [total_step]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have h1 := h j i
  have h2 := h (j+1) i
  have v1 := v j i
  have v2 := v j (i+1)
  unfold run rise
  omega

theorem Segment.run_inc (r : Segment s t q A) (hj : j<q) {i z : ℕ}
    (le : i≤z) : run s A i j ≤ run s A z j := by
  induction z with
  | zero =>
    have : i=0 := by omega
    rw [this]
  | succ z ih =>
    by_cases h : i=z+1
    · rw [h]
    have u := ih (by omega)
    have v := r.steps hj z z
    have := balance s A z j
    omega

theorem Segment.full (r : Segment s t q A) (j : ℕ) :
    run s A s j = A j := by
  unfold run field
  rw [Nat.mul_div_cancel_left _ r.pos,Nat.mul_div_cancel_left _ r.pos,
    total_step,Nat.add_sub_cancel_left]

theorem Segment.before_last (r : Segment s t q A) (hj : j<q) (hi : i<s) :
    run s A i j < A j := by
  have upper := delta_bounds r.pos
    (Nat.mul_le_mul_left i (show total j A ≤ total (j+1) A by rw [total_step];omega))
  rw [total_step,Nat.mul_add i, Nat.add_sub_cancel_left] at upper
  have u := Nat.mul_le_mul_right (A j) (show i+1 ≤ s from hi)
  rw [Nat.succ_mul] at u
  have lo := r.minimum j hj
  unfold run field
  rw [total_step,Nat.mul_add i]
  by_contra! bad
  have b := Nat.mul_le_mul_right s bad
  rw [Nat.mul_comm (A j) s] at b
  omega

#print axioms Segment.shift
#print axioms Segment.before_last
end PalletLoading.Staggered
