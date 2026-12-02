import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ProphetUniqueness

open BigOperators

noncomputable section

def clamp (x lo hi : ℝ) : ℝ := min hi (max x lo)

theorem abs_max_sub_max_le {x x' y y' L : ℝ} (hx : |x - x'| ≤ L)
    (hy : |y - y'| ≤ L) : |max x y - max x' y'| ≤ L := by
  rw [abs_le] at hx hy ⊢
  have h₁ : max x y ≤ max x' y' + L := max_le
    (by linarith [le_max_left x' y']) (by linarith [le_max_right x' y'])
  have h₂ : max x' y' ≤ max x y + L := max_le
    (by linarith [le_max_left x y]) (by linarith [le_max_right x y])
  constructor <;> linarith

theorem abs_min_sub_min_le {x x' y y' L : ℝ} (hx : |x - x'| ≤ L)
    (hy : |y - y'| ≤ L) : |min x y - min x' y'| ≤ L := by
  rw [abs_le] at hx hy ⊢
  have h₁ : min x y - L ≤ min x' y' := le_min
    (by linarith [min_le_left x y]) (by linarith [min_le_right x y])
  have h₂ : min x' y' - L ≤ min x y := le_min
    (by linarith [min_le_left x' y']) (by linarith [min_le_right x' y'])
  constructor <;> linarith

theorem clamp_lipschitz {x x' lo lo' hi hi' L : ℝ}
    (hx : |x - x'| ≤ L) (hlo : |lo - lo'| ≤ L) (hhi : |hi - hi'| ≤ L) :
    |clamp x lo hi - clamp x' lo' hi'| ≤ L :=
  abs_min_sub_min_le hhi (abs_max_sub_max_le hx hlo)

theorem max_eq_call (x d : ℝ) : max x d = d + max (x - d) 0 := by
  by_cases h : x ≤ d
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  · have h' : d ≤ x := (lt_of_not_ge h).le
    rw [max_eq_left h', max_eq_left (sub_nonneg.mpr h')]
    ring

theorem clamp_eq_calls {x lo hi : ℝ} (h : lo ≤ hi) :
    clamp x lo hi = lo + max (x - lo) 0 - max (x - hi) 0 := by
  rw [clamp]
  by_cases h₁ : x ≤ lo
  · rw [max_eq_right h₁, min_eq_right h, max_eq_right (sub_nonpos.mpr h₁),
        max_eq_right (sub_nonpos.mpr (le_trans h₁ h))]
    ring
  · have h₁' : lo ≤ x := (lt_of_not_ge h₁).le
    rw [max_eq_left h₁', max_eq_left (sub_nonneg.mpr h₁')]
    by_cases h₂ : x ≤ hi
    · rw [min_eq_right h₂, max_eq_right (sub_nonpos.mpr h₂)]
      ring
    · have h₂' : hi ≤ x := (lt_of_not_ge h₂).le
      rw [min_eq_left h₂', max_eq_left (sub_nonneg.mpr h₂')]
      ring

variable {ι : Type*} [Fintype ι]

/-- The same finite index is used for both body variables. The separate atom of mass
z is zero in both laws. -/
def mean (z : ℝ) (w b : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  z * f 0 + ∑ i, w i * f (b i)

theorem mean_lower {z l : ℝ} {w b : ι → ℝ} {f : ℝ → ℝ}
    (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i) (htot : ∑ i, w i = 1 - z)
    (hl : ∀ x, l ≤ f x) : l ≤ mean z w b f := by
  have hlow : (∑ i, w i * l) ≤ ∑ i, w i * f (b i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl (b i)) (hw i)
  rw [← Finset.sum_mul, htot] at hlow
  calc
    l = z * l + (1 - z) * l := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hl 0) hz) hlow

theorem mean_upper {z u : ℝ} {w b : ι → ℝ} {f : ℝ → ℝ}
    (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i) (htot : ∑ i, w i = 1 - z)
    (hu : ∀ x, f x ≤ u) : mean z w b f ≤ u := by
  have hhigh : (∑ i, w i * f (b i)) ≤ ∑ i, w i * u :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu (b i)) (hw i)
  rw [← Finset.sum_mul, htot] at hhigh
  calc
    _ ≤ z * u + (1 - z) * u := add_le_add
      (mul_le_mul_of_nonneg_left (hu 0) hz) hhigh
    _ = u := by ring

/-- Coupled estimate with a stronger error bound on the shared atom at zero. -/
theorem mean_distance {z e L : ℝ} {w b b' : ι → ℝ} {f g : ℝ → ℝ}
    (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i) (htot : ∑ i, w i = 1 - z)
    (htail : |f 0 - g 0| ≤ e) (hbody : ∀ i, |f (b i) - g (b' i)| ≤ L) :
    |mean z w b f - mean z w b' g| ≤ z * e + (1 - z) * L := by
  unfold mean
  have heq : z * f 0 + ∑ i, w i * f (b i) -
      (z * g 0 + ∑ i, w i * g (b' i)) =
      z * (f 0 - g 0) + ∑ i, w i * (f (b i) - g (b' i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq]
  calc
    _ ≤ |z * (f 0 - g 0)| + |∑ i, w i * (f (b i) - g (b' i))| := abs_add_le _ _
    _ ≤ z * e + ∑ i, w i * L := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg hz]
        exact mul_le_mul_of_nonneg_left htail hz
      · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
        intro i _
        rw [abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hbody i) (hw i)
    _ = _ := by rw [← Finset.sum_mul, htot]

/-- Index 0 is the first slot marginal, and index j+1 is the next one. -/
def step (c z : ℝ) (w b : ι → ℝ) (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => c + mean z w b (fun y => max y (d 0))
  | j + 1 => mean z w b (fun y => clamp y (d (j + 1)) (d j))

def marginals (c z : ℝ) (w b : ι → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | t + 1 => step c z w b (marginals c z w b t)

theorem step_order {c z : ℝ} {w b : ι → ℝ} {d : ℕ → ℝ}
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i)
    (htot : ∑ i, w i = 1 - z) (hd : ∀ j, 0 ≤ d j)
    (horder : ∀ j, d (j + 1) ≤ d j) :
    (∀ j, 0 ≤ step c z w b d j) ∧
      (∀ j, step c z w b d (j + 1) ≤ step c z w b d j) := by
  have hfirst : d 0 ≤ step c z w b d 0 := by
    have hl : d 0 ≤ mean z w b (fun y => max y (d 0)) :=
      mean_lower hz hw htot (fun y => le_max_right y (d 0))
    simp only [step]
    linarith
  have hnext (j : ℕ) : d (j + 1) ≤ step c z w b d (j + 1) ∧
      step c z w b d (j + 1) ≤ d j := by
    simp only [step]
    constructor
    · apply mean_lower hz hw htot
      intro y
      exact le_min (horder j) (le_max_right y (d (j + 1)))
    · apply mean_upper hz hw htot
      intro y
      exact min_le_left _ _
  constructor
  · intro j
    cases j with
    | zero => exact le_trans (hd 0) hfirst
    | succ j => exact le_trans (hd (j + 1)) (hnext j).1
  · intro j
    cases j with
    | zero => exact le_trans (hnext 0).2 hfirst
    | succ j => exact le_trans (hnext (j + 1)).2 (hnext j).1

theorem marginals_order (c z : ℝ) (w b : ι → ℝ)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i)
    (htot : ∑ i, w i = 1 - z) (t : ℕ) :
    (∀ j, 0 ≤ marginals c z w b t j) ∧
      (∀ j, marginals c z w b t (j + 1) ≤ marginals c z w b t j) := by
  induction t with
  | zero => simp [marginals]
  | succ t ih => exact step_order hc hz hw htot ih.1 ih.2

def call (z : ℝ) (w b : ι → ℝ) (d : ℝ) : ℝ :=
  mean z w b (fun y => max (y - d) 0)

theorem step_first_call {c z : ℝ} {w b : ι → ℝ} {d : ℕ → ℝ}
    (htot : ∑ i, w i = 1 - z) :
    step c z w b d 0 = d 0 + call z w b (d 0) + c := by
  simp only [step, call, mean, max_eq_call _ (d 0), mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, htot]
  ring

theorem step_later_calls {c z : ℝ} {w b : ι → ℝ} {d : ℕ → ℝ} {j : ℕ}
    (htot : ∑ i, w i = 1 - z) (h : d (j + 1) ≤ d j) :
    step c z w b d (j + 1) =
      d (j + 1) + call z w b (d (j + 1)) - call z w b (d j) := by
  simp only [step, call, mean, clamp_eq_calls h, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, htot]
  ring

/-- Finite Bellman values, including the escaped bonus c at every live step. -/
def bellman (c z : ℝ) (w b : ι → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | t + 1, j + 1 =>
      bellman c z w b t (j + 1) +
      call z w b (bellman c z w b t (j + 1) - bellman c z w b t j) + c

theorem marginals_eq_bellman (c z : ℝ) (w b : ι → ℝ)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i)
    (htot : ∑ i, w i = 1 - z) (t j : ℕ) :
    marginals c z w b t j = bellman c z w b t (j + 1) - bellman c z w b t j := by
  induction t generalizing j with
  | zero => simp [marginals, bellman]
  | succ t ih =>
    cases j with
    | zero =>
      simp only [marginals, step_first_call htot, bellman]
      rw [ih 0]
      have hzval : bellman c z w b t 0 = 0 := by cases t <;> rfl
      rw [hzval]
      ring
    | succ j =>
      have h := (marginals_order c z w b hc hz hw htot t).2 j
      simp only [marginals, step_later_calls htot h, bellman]
      rw [ih j, ih (j + 1)]
      ring

theorem step_distance {c z e L : ℝ} {w b b' : ι → ℝ} {d d' : ℕ → ℝ}
    (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i) (htot : ∑ i, w i = 1 - z)
    (hel : e ≤ L) (hbody : ∀ i, |b i - b' i| ≤ L)
    (hd : ∀ j, 0 ≤ d j) (hd' : ∀ j, 0 ≤ d' j)
    (horder : ∀ j, d (j + 1) ≤ d j) (horder' : ∀ j, d' (j + 1) ≤ d' j)
    (hdd : ∀ j, |d j - d' j| ≤ e) (j : ℕ) :
    |step c z w b d j - step c z w b' d' j| ≤ z * e + (1 - z) * L := by
  cases j with
  | zero =>
    simp only [step, add_sub_add_left_eq_sub]
    apply mean_distance hz hw htot
    · simpa only [max_eq_right (hd 0), max_eq_right (hd' 0)] using hdd 0
    · intro i
      exact abs_max_sub_max_le (hbody i) (le_trans (hdd 0) hel)
  | succ j =>
    simp only [step]
    apply mean_distance hz hw htot
    · simpa only [clamp, max_eq_right (hd (j + 1)), max_eq_right (hd' (j + 1)),
        min_eq_right (horder j), min_eq_right (horder' j)] using hdd (j + 1)
    · intro i
      exact clamp_lipschitz (hbody i) (le_trans (hdd (j + 1)) hel)
        (le_trans (hdd j) hel)

theorem geometric_distance (c z L : ℝ) (w b b' : ι → ℝ)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i)
    (htot : ∑ i, w i = 1 - z) (hL : 0 ≤ L)
    (hbody : ∀ i, |b i - b' i| ≤ L) (t j : ℕ) :
    |marginals c z w b t j - marginals c z w b' t j| ≤ (1 - z^t) * L := by
  induction t generalizing j with
  | zero => simp [marginals]
  | succ t ih =>
    have e_le : (1 - z^t) * L ≤ L := by
      have := mul_nonneg (pow_nonneg hz t) hL
      linarith
    have h := marginals_order c z w b hc hz hw htot t
    have h' := marginals_order c z w b' hc hz hw htot t
    calc
      _ ≤ z * ((1 - z^t) * L) + (1 - z) * L :=
        step_distance hz hw htot e_le hbody h.1 h'.1 h.2 h'.2 ih j
      _ = _ := by rw [pow_succ]; ring

/-- Return one computed slot marginal for each contact bin. -/
def reconstruct (c z : ℝ) (w : ι → ℝ) (time slot : ι → ℕ) (b : ι → ℝ) : ι → ℝ :=
  fun i => marginals c z w b (time i) (slot i)

theorem reconstruct_contracts (c z L : ℝ) (w b b' : ι → ℝ) (time slot : ι → ℕ)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (htot : ∑ i, w i = 1 - z) (hL : 0 ≤ L)
    (hbody : ∀ i, |b i - b' i| ≤ L) (T : ℕ) (hT : ∀ i, time i ≤ T) (i : ι) :
    |reconstruct c z w time slot b i - reconstruct c z w time slot b' i| ≤
      (1 - z^T) * L := by
  have hp : z^T ≤ z^(time i) := pow_le_pow_of_le_one hz hz1 (hT i)
  exact le_trans (geometric_distance c z L w b b' hc hz hw htot hL hbody _ _)
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hp 1) hL)

theorem reconstruct_fixed_unique (c z : ℝ) (w b b' : ι → ℝ) (time slot : ι → ℕ)
    (hc : 0 ≤ c) (hz : 0 < z) (hw : ∀ i, 0 ≤ w i)
    (htot : ∑ i, w i = 1 - z) (T : ℕ) (hT : ∀ i, time i ≤ T)
    (hfix : reconstruct c z w time slot b = b)
    (hfix' : reconstruct c z w time slot b' = b') : b = b' := by
  classical
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => |b i - b' i|) ⟨i, Finset.mem_univ _⟩
  let L := |b j - b' j|
  have hbody (i : ι) : |b i - b' i| ≤ L := hj i (Finset.mem_univ _)
  have hL : 0 < L := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hi)) (hbody i)
  have hz1 : z ≤ 1 := by
    have hn : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
    linarith
  have h := reconstruct_contracts c z L w b b' time slot hc hz.le hz1 hw htot
    hL.le hbody T hT j
  rw [hfix, hfix'] at h
  change L ≤ (1 - z^T) * L at h
  have hp : 0 < z^T * L := mul_pos (pow_pos hz T) hL
  linarith

#print axioms clamp_lipschitz
#print axioms marginals_eq_bellman
#print axioms geometric_distance
#print axioms reconstruct_contracts
#print axioms reconstruct_fixed_unique

end

end ProphetUniqueness
