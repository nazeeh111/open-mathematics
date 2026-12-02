import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Ring

namespace Prophet58.FiniteSearch

variable {R : Type*} [AddCommMonoid R]

/-- A path from the origin records its endpoint and total cost.
Costs are indexed by the departure vertex. -/
inductive Path (selection rejection : ℕ → ℕ → R) : ℕ → ℕ → R → Prop
  | origin : Path selection rejection 0 0 0
  | select {a b cost} : Path selection rejection a b cost →
      Path selection rejection (a + 1) b (cost + selection a b)
  | reject {a b cost} : Path selection rejection a b cost →
      Path selection rejection a (b + 1) (cost + rejection a b)

variable [LinearOrder R] [IsOrderedAddMonoid R]

/-- The row recurrence, stated as a function of the ending vertex. -/
def shortest (selection rejection : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, 0 => 0
  | a + 1, 0 => shortest selection rejection a 0 + selection a 0
  | 0, b + 1 => shortest selection rejection 0 b + rejection 0 b
  | a + 1, b + 1 => min
      (shortest selection rejection a (b + 1) + selection a (b + 1))
      (shortest selection rejection (a + 1) b + rejection (a + 1) b)

omit [IsOrderedAddMonoid R] in
theorem shortest_attained (selection rejection : ℕ → ℕ → R) (a b : ℕ) :
    Path selection rejection a b (shortest selection rejection a b) := by
  induction a generalizing b with
  | zero =>
    induction b with
    | zero =>
      rw [shortest]
      exact Path.origin
    | succ b ih =>
      simpa only [shortest] using Path.reject ih
  | succ a ha =>
    induction b with
    | zero =>
      simpa only [shortest] using Path.select (ha 0)
    | succ b hb =>
      rw [shortest]
      by_cases h : shortest selection rejection a (b + 1) + selection a (b + 1) ≤
          shortest selection rejection (a + 1) b + rejection (a + 1) b
      · rw [min_eq_left h]
        exact Path.select (ha (b + 1))
      · rw [min_eq_right (le_of_not_ge h)]
        exact Path.reject hb

theorem shortest_le_path {selection rejection : ℕ → ℕ → R} {a b : ℕ} {cost : R}
    (p : Path selection rejection a b cost) :
    shortest selection rejection a b ≤ cost := by
  induction p with
  | origin => rw [shortest]
  | @select a b cost _ ih =>
    cases b with
    | zero => simpa only [shortest] using add_le_add_right ih (selection a 0)
    | succ b =>
      rw [shortest]
      exact min_le_left _ _ |>.trans (add_le_add_right ih (selection a (b + 1)))
  | @reject a b cost _ ih =>
    cases a with
    | zero => simpa only [shortest] using add_le_add_right ih (rejection 0 b)
    | succ a =>
      rw [shortest]
      exact min_le_right _ _ |>.trans (add_le_add_right ih (rejection (a + 1) b))

/-- The same recurrence under the reverse order, which turns cells into max. -/
abbrev longest (selection rejection : ℕ → ℕ → R) : ℕ → ℕ → R :=
  shortest (R := Rᵒᵈ) selection rejection

omit [IsOrderedAddMonoid R] in
theorem longest_attained (selection rejection : ℕ → ℕ → R) (a b : ℕ) :
    Path selection rejection a b (longest selection rejection a b) :=
  shortest_attained (R := Rᵒᵈ) selection rejection a b

theorem path_le_longest {selection rejection : ℕ → ℕ → R} {a b : ℕ} {cost : R}
    (p : Path selection rejection a b cost) :
    cost ≤ longest selection rejection a b :=
  shortest_le_path (R := Rᵒᵈ) p

omit [IsOrderedAddMonoid R] in
theorem longest_cell (selection rejection : ℕ → ℕ → R) (a b : ℕ) :
    longest selection rejection (a + 1) (b + 1) = max
      (longest selection rejection a (b + 1) + selection a (b + 1))
      (longest selection rejection (a + 1) b + rejection (a + 1) b) := by
  exact shortest.eq_4 (R := Rᵒᵈ) selection rejection a b

#print axioms shortest_attained
#print axioms shortest_le_path
#print axioms longest_attained
#print axioms path_le_longest
#print axioms longest_cell


section Interpolation

variable {A : Type*} [CommRing A]

def interpolate (t x y : A) : A := (1 - t) * x + t * y

private theorem interpolate_add (t x y u v : A) :
    interpolate t x y + interpolate t u v = interpolate t (x + u) (y + v) := by
  unfold interpolate
  ring

/-- A path with interpolated edge costs uses the same sequence of decisions
at both endpoints. Its total cost is the corresponding interpolation. -/
theorem path_interpolates {s₀ r₀ s₁ r₁ : ℕ → ℕ → A} {t : A} {a b : ℕ} {cost : A}
    (p : Path (fun i j => interpolate t (s₀ i j) (s₁ i j))
      (fun i j => interpolate t (r₀ i j) (r₁ i j)) a b cost) :
    ∃ c₀ c₁, Path s₀ r₀ a b c₀ ∧ Path s₁ r₁ a b c₁ ∧ cost = interpolate t c₀ c₁ := by
  induction p with
  | origin =>
    exact ⟨0, 0, Path.origin, Path.origin, by simp [interpolate]⟩
  | @select a b cost _ ih =>
    obtain ⟨c₀, c₁, p₀, p₁, rfl⟩ := ih
    exact ⟨_, _, Path.select p₀, Path.select p₁, interpolate_add _ _ _ _ _⟩
  | @reject a b cost _ ih =>
    obtain ⟨c₀, c₁, p₀, p₁, rfl⟩ := ih
    exact ⟨_, _, Path.reject p₀, Path.reject p₁, interpolate_add _ _ _ _ _⟩

variable [LinearOrder A] [IsStrictOrderedRing A]

/-- Endpoint bounds for the shortest path certify the whole affine interval.
The benchmark need only be bounded by the interpolated tangent values. -/
theorem affine_interval_certificate
    (s₀ r₀ s₁ r₁ : ℕ → ℕ → A) (a b : ℕ) (t rate off₀ off₁ tan₀ tan₁ benchmark : A)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hRate : 0 ≤ rate)
    (h₀ : rate * tan₀ ≤ off₀ + shortest s₀ r₀ a b)
    (h₁ : rate * tan₁ ≤ off₁ + shortest s₁ r₁ a b)
    (hBenchmark : benchmark ≤ interpolate t tan₀ tan₁) :
    rate * benchmark ≤ interpolate t off₀ off₁ +
      shortest (fun i j => interpolate t (s₀ i j) (s₁ i j))
        (fun i j => interpolate t (r₀ i j) (r₁ i j)) a b := by
  obtain ⟨c₀, c₁, p₀, p₁, hc⟩ := path_interpolates (shortest_attained
    (fun i j => interpolate t (s₀ i j) (s₁ i j))
    (fun i j => interpolate t (r₀ i j) (r₁ i j)) a b)
  rw [hc, interpolate_add]
  have hTan₀ := h₀.trans (add_le_add_left (shortest_le_path p₀) off₀)
  have hTan₁ := h₁.trans (add_le_add_left (shortest_le_path p₁) off₁)
  calc
    rate * benchmark ≤ rate * interpolate t tan₀ tan₁ :=
      mul_le_mul_of_nonneg_left hBenchmark hRate
    _ = interpolate t (rate * tan₀) (rate * tan₁) := by unfold interpolate; ring
    _ ≤ interpolate t (off₀ + c₀) (off₁ + c₁) := by
      unfold interpolate
      exact add_le_add (mul_le_mul_of_nonneg_left hTan₀ (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left hTan₁ ht₀)

#print axioms path_interpolates
#print axioms affine_interval_certificate

end Interpolation

end Prophet58.FiniteSearch
