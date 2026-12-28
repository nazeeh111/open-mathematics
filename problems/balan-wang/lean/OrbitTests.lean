import Complement

/-! Two strict finite upper tests. All thresholds are squared.
The metric test also covers representatives with some short rows. -/

noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m r : ℕ}
variable {a b : ArrayR n m} {B : Fin r → Sites n} {v : ArrayR r m}
         {p : Fin r → ℝ} {t h : ℝ}

/-- Rows of a change of signal variables. -/
def onRows (P : ArrayR m m) (x : Vec m) : Vec m := fun j => ip (P j) x

theorem sq_onRows (P : ArrayR m m) (x : Vec m) :
    sq (onRows P x) = ∑ j, ip (P j) x ^ 2 := by
  rw [sq_sum]
  rfl

def mixedTest (a : ArrayR n m) (B : Fin r → Sites n) (v : ArrayR r m)
    (p : Fin r → ℝ) (x : Vec m) : ℝ :=
  ∑ k, p k * ∑ i ∈ B k, ip (a i) (v k) ^ 2 * ip (a i) x ^ 2

def mixedMass (v : ArrayR r m) (p : Fin r → ℝ) (x : Vec m) : ℝ :=
  ∑ k, p k * ip (v k) x ^ 2

theorem mixedTest_trace (a : ArrayR n m) (B : Fin r → Sites n)
    (v : ArrayR r m) (p : Fin r → ℝ) (P : ArrayR m m) :
    ∑ j, mixedTest a B v p (P j) =
      ∑ k, p k * ∑ i ∈ B k, ip (a i) (v k) ^ 2 * sq (onRows P (a i)) := by
  unfold mixedTest
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, sq_onRows]
  simp only [ip_comm (a i)]

theorem mixedMass_trace (v : ArrayR r m) (p : Fin r → ℝ) (P : ArrayR m m) :
    ∑ j, mixedMass v p (P j) = ∑ k, p k * sq (onRows P (v k)) := by
  unfold mixedMass
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum, sq_onRows]
  simp only [ip_comm (v k)]

/-- The thresholds and block sizes may vary between probes.
This allows a lower frame bound on the complete set alongside
a score target on all square blocks. -/
theorem orbit_tests (hu : ∀ i, sq (a i) = 1) (hb : ∀ i, sq (b i) ≤ 1)
    (P : ArrayR m m) (hn : ∃ j, P j ≠ 0) (w : Fin n → ℝ)
    (hw : ∀ i x, ip (b i) (onRows P x) = w i * ip (a i) x)
    (hp : ∀ k, 0 ≤ p k) (q : Fin r → ℝ)
    (cert : ∀ x ≠ 0, mixedTest a B v p x < mixedMass v (fun k => p k * q k) x) :
    ¬ (∀ k, q k * sq (onRows P (v k)) ≤ ∑ i ∈ B k, ip (b i) (onRows P (v k)) ^ 2) := by
  intro lower
  have rows (i : Fin n) : w i ^ 2 ≤ sq (onRows P (a i)) := by
    have hcs := ip_sq (b i) (onRows P (a i))
    rw [hw, ← sq, hu, mul_one] at hcs
    exact hcs.trans (mul_le_of_le_one_left (sq_ge _) (hb i))
  have strict : ∑ j, mixedTest a B v p (P j) <
      ∑ j, mixedMass v (fun k => p k * q k) (P j) := by
    apply sum_lt_sum
    · intro j _
      by_cases e : P j = 0
      · simp [e, mixedTest, mixedMass]
      exact (cert _ e).le
    · obtain ⟨j,hj⟩ := hn
      exact ⟨j, mem_univ j, cert _ hj⟩
  rw [mixedTest_trace, mixedMass_trace] at strict
  apply (not_le.mpr strict)
  apply sum_le_sum
  intro k _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hp k)
  refine (lower k).trans ?_
  apply sum_le_sum
  intro i _
  rw [hw, mul_pow, mul_comm (w i ^ 2)]
  exact mul_le_mul_of_nonneg_left (rows i) (sq_nonneg _)

/-- A positive definite difference of test forms bounds every right
map and every further row scaling that satisfies the row length cap.
Taking P to be the inverse of the right map gives the evaluation identity. -/
theorem orbit_upper (hu : ∀ i, sq (a i) = 1) (hb : ∀ i, sq (b i) ≤ 1)
    (ht : Bound b t)
    (P : ArrayR m m) (hn : ∃ j, P j ≠ 0) (w : Fin n → ℝ)
    (hw : ∀ i x, ip (b i) (onRows P x) = w i * ip (a i) x)
    (hc : ∀ k, (B k).card = m) (hp : ∀ k, 0 ≤ p k)
    (cert : ∀ x ≠ 0, mixedTest a B v p x < h * mixedMass v p x) :
    t < h := by
  by_contra! hnth
  have dual (x : Vec m) (hx : x ≠ 0) :
      mixedTest a B v p x < mixedMass v (fun k => p k * h) x := by
    have e : mixedMass v (fun k => p k * h) x = h * mixedMass v p x := by
      unfold mixedMass
      rw [mul_sum]
      exact sum_congr rfl (fun k _ => by ring)
    rw [e]
    exact cert x hx
  apply orbit_tests hu hb P hn w hw hp (fun _ => h) dual
  intro k
  exact (mul_le_mul_of_nonneg_right hnth (sq_ge _)).trans (ht _ (hc k) _)

/-- Strict coefficient inequalities for nonnegative diagonal scalings.
The squared lower score compares a block's energy to the entire energy. -/
theorem parseval_upper (hp : ∀ k, 0 ≤ p k)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∃ i, 0 < w i)
    (ht : ∀ k, t * (∑ i, w i * ip (a i) (v k) ^ 2) ≤
      ∑ i ∈ B k, w i * ip (a i) (v k) ^ 2)
    (cert : ∀ i, 0 < ∑ k, p k * (h - if i ∈ B k then 1 else 0) *
      ip (a i) (v k) ^ 2) :
    t < h := by
  classical
  by_contra! hnth
  let G (i : Fin n) (k : Fin r) :=
    p k * (h - if i ∈ B k then 1 else 0) * ip (a i) (v k) ^ 2
  have strict : 0 < ∑ i, w i * ∑ k, G i k := by
    apply sum_pos'
    · intro i _
      exact mul_nonneg (hw _) (cert _).le
    · obtain ⟨i,hi⟩ := hw'
      exact ⟨i, mem_univ i, mul_pos hi (cert i)⟩
  simp only [mul_sum] at strict
  rw [sum_comm] at strict
  apply (not_le.mpr strict)
  apply sum_nonpos
  intro k _
  let f (i : Fin n) := w i * ip (a i) (v k) ^ 2
  have e : ∑ i, w i * G i k =
      p k * (h * (∑ i, f i) - ∑ i ∈ B k, f i) := by
    have ef : ∑ i ∈ B k, f i = ∑ i, if i ∈ B k then f i else 0 := by
      rw [← sum_filter]
      simp
    rw [ef, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    unfold G f
    split <;> ring
  rw [e]
  apply mul_nonpos_of_nonneg_of_nonpos (hp _)
  apply sub_nonpos.mpr
  exact (mul_le_mul_of_nonneg_right hnth
    (sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)))).trans (ht k)

#print axioms CriticalFrames.Geometry.orbit_tests
#print axioms CriticalFrames.Geometry.orbit_upper
#print axioms CriticalFrames.Geometry.parseval_upper

end CriticalFrames.Geometry
