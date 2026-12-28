import MeanExchange

/-! Finite steps for the varying-angle argument.

The two common-product lemmas use arithmetic-geometric mean with
integer weights (1,1,2,2) and (2,2,3,3). They give the fourth-root
and cube-root bounds after averaging over the omitted row. The inputs
are the four positive mean bounds and the labelwise product identity.
The remaining lemmas control the angular mass, the resulting error
in a narrow slab, and the alternative between the two count tests.
The final equivalence is used for the exact finite spectral check.
-/
noncomputable section
open Finset
namespace CriticalFrames.MixedWidths

theorem four_means {x y u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : x+y+2*u+2*v ≤ 6) :
    x*y*u^2*v^2 ≤ 1 := by
  let s := (x+y)/2
  have s0 : 0 ≤ s := by unfold s; linarith
  have s3 : s + u + v ≤ 3 := by unfold s; linarith
  have hxy : x*y ≤ s^2 := by
    unfold s
    nlinarith [sq_nonneg (x-y)]
  have huv : 4*(u*v) ≤ (3-s)^2 := by
    have h : (u+v)^2 ≤ (3-s)^2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith [sq_nonneg (u-v)]
  have hmax : s*(3-s)^2 ≤ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (s-1)) (show 0 ≤ 4-s by linarith)]
  have bound : s*(u*v) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left huv s0]
  calc
    _ = (x*y)*(u*v)^2 := by ring
    _ ≤ s^2*(u*v)^2 := mul_le_mul_of_nonneg_right hxy (sq_nonneg _)
    _ = (s*(u*v))^2 := by ring
    _ ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) bound 2

/-- A large unweighted discrepancy, or a large directional deficit.
All counts are normalized. A and B are the two unweighted counts.
X and Y are the marked counts. -/
theorem count_dichotomy {A B X Y M U C : ℝ}
    (hm : U ≤ C*M)
    (hB : B ≤ C*M) (hY : U ≤ Y)
    (narrow : A ≤ 2*C*M → X ≤ U/2) :
    U ≤ A-B ∨ U/2 ≤ Y-X := by
  by_cases ht : A ≤ 2*C*M
  · exact Or.inr (by linarith [narrow ht])
  · exact Or.inl (by linarith)

/-- Weighted AM–GM for the Euclidean comparison. -/
theorem four_means_euclidean {x y u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 2*x+2*y+3*u+3*v ≤ 10) :
    (x*y)^2*(u*v)^3 ≤ 1 := by
  let s := (x+y)/2
  let t := (u+v)/2
  have s0 : 0 ≤ s := by unfold s; linarith
  have t0 : 0 ≤ t := by unfold t; linarith
  have st : 2*s ≤ 5-3*t := by unfold s t; linarith
  have t5 : 0 ≤ 5-3*t := by linarith
  have hxy : x*y ≤ s^2 := by
    unfold s
    nlinarith [sq_nonneg (x-y)]
  have huv : u*v ≤ t^2 := by
    unfold t
    nlinarith [sq_nonneg (u-v)]
  have pos : 0 ≤ 4+8*t+12*t^2-9*t^3 := by
    linarith [mul_nonneg t0 t5,mul_nonneg (sq_nonneg t) t5]
  have hmax : (5-3*t)^2*t^3 ≤ 4 := by
    linarith only [mul_nonneg (sq_nonneg (t-1)) pos]
  have h : s^2*t^3 ≤ 1 := by
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2*s) st 2
    linarith only [hmax,mul_le_mul_of_nonneg_right h2 (pow_nonneg t0 3)]
  calc
    _ ≤ (s^2)^2*(t^2)^3 := mul_le_mul
        (pow_le_pow_left₀ (mul_nonneg hx hy) hxy 2)
        (pow_le_pow_left₀ (mul_nonneg hu hv) huv 3)
        (by positivity) (by positivity)
    _ = (s^2*t^3)^2 := by ring
    _ ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) h 2

/-- Interpret f,g as the two direct factors and h,k as inverse square
roots of the other two. The constant product is the ratio of the row
distances. Normalizing the four means needs no independence. -/
theorem exchange_product {ι : Type} (S : Finset ι) (ne : S.Nonempty)
    (f g h k : ι → ℝ) (a b c d r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (pos : ∀ i ∈ S, 0 ≤ f i ∧ 0 ≤ g i ∧ 0 ≤ h i ∧ 0 ≤ k i)
    (ef : ∑ i ∈ S, f i ≤ S.card * a)
    (eg : ∑ i ∈ S, g i ≤ S.card * b)
    (eh : ∑ i ∈ S, h i ≤ S.card * c)
    (ek : ∑ i ∈ S, k i ≤ S.card * d)
    (identity : ∀ i ∈ S, r = f i*g i*(h i)^2*(k i)^2) :
    r ≤ a*b*c^2*d^2 := by
  have av (x : ι → ℝ) (t : ℝ) (ht : 0 < t)
      (hx : ∑ i ∈ S, x i ≤ S.card * t) :
      ∑ i ∈ S, x i/t ≤ (S.card : ℝ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ ht).2 hx
  have find : ∃ i ∈ S, f i/a+g i/b+2*(h i/c)+2*(k i/d) ≤ 6 := by
    by_contra hh
    have hn : ∀ i ∈ S, (6:ℝ) < f i/a+g i/b+2*(h i/c)+2*(k i/d) := by
      intro i hi
      exact lt_of_not_ge (fun hu => hh ⟨i,hi,hu⟩)
    have gt : ∑ _i ∈ S, (6:ℝ) <
        ∑ i ∈ S, (f i/a+g i/b+2*(h i/c)+2*(k i/d)) :=
      Finset.sum_lt_sum_of_nonempty ne hn
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at gt
    linarith only [gt,av f a ha ef,av g b hb eg,av h c hc eh,av k d hd ek]
  obtain ⟨i,hi,havg⟩ := find
  obtain ⟨x,y,u,v⟩ := pos i hi
  have factor := four_means (div_nonneg x ha.le) (div_nonneg y hb.le)
    (div_nonneg u hc.le) (div_nonneg v hd.le) havg
  rw [identity i hi]
  have hdiv : (f i*g i*h i^2*k i^2)/(a*b*c^2*d^2) ≤ 1 := by
    convert factor using 1
    field_simp
  exact (div_le_one (by positivity)).1 hdiv

/-- Here the inverse factors have exponent two thirds, so the
constant product is the square of the distance ratio. -/
theorem exchange_euclidean {ι : Type} (S : Finset ι) (ne : S.Nonempty)
    (f g h k : ι → ℝ) (a b c d r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (pos : ∀ i ∈ S, 0 ≤ f i ∧ 0 ≤ g i ∧ 0 ≤ h i ∧ 0 ≤ k i)
    (ef : ∑ i ∈ S, f i ≤ S.card * a)
    (eg : ∑ i ∈ S, g i ≤ S.card * b)
    (eh : ∑ i ∈ S, h i ≤ S.card * c)
    (ek : ∑ i ∈ S, k i ≤ S.card * d)
    (identity : ∀ i ∈ S, r = (f i*g i)^2*(h i*k i)^3) :
    r ≤ (a*b)^2*(c*d)^3 := by
  have av (x : ι → ℝ) (t : ℝ) (ht : 0 < t)
      (hx : ∑ i ∈ S, x i ≤ S.card * t) :
      ∑ i ∈ S, x i/t ≤ (S.card : ℝ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ ht).2 hx
  have find : ∃ i ∈ S, 2*(f i/a)+2*(g i/b)+3*(h i/c)+3*(k i/d) ≤ 10 := by
    by_contra hh
    have hn : ∀ i ∈ S, (10:ℝ) < 2*(f i/a)+2*(g i/b)+3*(h i/c)+3*(k i/d) := by
      intro i hi
      exact lt_of_not_ge (fun hu => hh ⟨i,hi,hu⟩)
    have gt : ∑ _i ∈ S, (10:ℝ) <
        ∑ i ∈ S, (2*(f i/a)+2*(g i/b)+3*(h i/c)+3*(k i/d)) :=
      Finset.sum_lt_sum_of_nonempty ne hn
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at gt
    linarith only [gt,av f a ha ef,av g b hb eg,av h c hc eh,av k d hd ek]
  obtain ⟨i,hi,havg⟩ := find
  obtain ⟨x,y,u,v⟩ := pos i hi
  have factor := four_means_euclidean (div_nonneg x ha.le) (div_nonneg y hb.le)
    (div_nonneg u hc.le) (div_nonneg v hd.le) havg
  rw [identity i hi]
  have hdiv : ((f i*g i)^2*(h i*k i)^3)/((a*b)^2*(c*d)^3) ≤ 1 := by
    convert factor using 1
    field_simp
  exact (div_le_one (by positivity)).1 hdiv

/-- Weighted Cauchy–Schwarz when the count M can vanish.
A is the rescaled mass V times the normalized sum of row lengths. -/
theorem angular_mass {ι : Type} (S : Finset ι) (p A M : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hm : ∀ i ∈ S, 0 ≤ M i)
    (zero : ∀ i ∈ S, M i = 0 → A i = 0)
    (positive : 0 < ∑ i ∈ S, p i * M i) :
    (∑ i ∈ S, p i * A i)^2 ≤
    (∑ i ∈ S, p i * M i)*(∑ i ∈ S, p i * (A i ^ 2 / M i)) := by
  let a := ∑ i ∈ S, p i * A i
  let m := ∑ i ∈ S, p i * M i
  let r := a / m
  have term (i : ι) (hi : i ∈ S) :
      2*r*(p i * A i)-r^2*(p i * M i) ≤ p i * (A i^2 / M i) := by
    rw [show 2*r*(p i * A i)-r^2*(p i * M i) = p i*(2*r*A i-r^2*M i) by ring]
    apply mul_le_mul_of_nonneg_left _ (hp i hi)
    rcases (hm i hi).eq_or_lt with hz|hz
    · simp [zero i hi hz.symm,hz.symm]
    rw [le_div_iff₀ hz]
    linarith only [sq_nonneg (A i-r*M i)]
  have h := sum_le_sum term
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at h
  have pos : 0 < m := positive
  change 2*r*a-r^2*m ≤ _ at h
  change a^2 ≤ m * _
  have identity : m*(2*r*a-r^2*m) = a^2 := by
    unfold r
    field_simp
    ring
  exact identity.symm.le.trans (mul_le_mul_of_nonneg_left h pos.le)

/-- With s = s₀ V²/M and t = t₀/V, the product s t M costs only s₀ t₀ V. -/
theorem narrow_error {s₀ t₀ V M L : ℝ} (hV : 0 < V) (hm : 0 < M)
    (h : s₀ * L * t₀ ≤ 1/2) :
    s₀ * V^2 / M * L * (t₀ / V) * M ≤ V/2 := by
  rw [show s₀ * V^2 / M * L * (t₀ / V) * M = (s₀ * L * t₀)*V by
    field_simp
    ring]
  linarith only [mul_le_mul_of_nonneg_right h hV.le]

/-- Scalar step in the test of a spectral sum with the weakest direction removed. -/
theorem resolvent_test {z x q h : ℝ} (hz : 0 < z) (hx : z < x) :
    h < q-z/(x-z) ↔ h < q ∧ z+z/(q-h) < x := by
  have gap := sub_pos.mpr hx
  rw [lt_sub_comm,add_comm z,← lt_sub_iff_add_lt]
  constructor
  · intro lt
    have gt := (div_pos hz gap).trans lt
    exact ⟨sub_pos.mp gt, (div_lt_iff₀ gt).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ gap).mp lt)⟩
  · rintro ⟨gt,lt⟩
    rw [div_lt_iff₀ gap,mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr gt)).mp lt

#print axioms four_means
#print axioms exchange_product
#print axioms four_means_euclidean
#print axioms exchange_euclidean
#print axioms angular_mass
#print axioms narrow_error
#print axioms count_dichotomy
#print axioms resolvent_test

end CriticalFrames.MixedWidths
