import Duals

/-! Two implications for finite arrays. Thresholds for squared norms are used
throughout. Frequency pairing enters through a real Gram identity. -/

noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m k r : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n}

/-- A lower bound on the block holds for its transpose as well. -/
theorem Stable.synthesis (h : Stable a t) (hs : S.card = m) (y : Fin n → ℝ) :
    t * (∑ i ∈ S, y i ^ 2) ≤ sq (∑ i ∈ S, y i • a i) := by
  refine le_trans (le_of_eq ?_) (h.coeff_bound hs (∑ i ∈ S, y i • a i))
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [ip_sum, sum_eq_single_of_mem i hi]
  · rw [ip_smul, ip_comm, h.dual_ip hs.le hi hi, if_pos rfl, mul_one]
  · intro j hj hn
    rw [ip_smul, ip_comm, h.dual_ip hs.le hj hi, if_neg hn.symm, mul_zero]

def rayEnergy (c s : Fin n → ℝ) (S : Sites n) (y : Fin n → ℝ) : ℝ :=
  (∑ i ∈ S, y i * c i)^2 + (∑ i ∈ S, y i * s i)^2

theorem paired_gram (w : Fin k → ℝ) (c s : Fin k → Fin n → ℝ)
    (gram : ∀ i j, ip (a i) (a j) = ∑ l, w l * (c l i * c l j + s l i * s l j))
    (S : Sites n) (y : Fin n → ℝ) :
    sq (∑ i ∈ S, y i • a i) = ∑ l, w l * rayEnergy (c l) (s l) S y := by
  rw [sq, sum_ip]
  simp only [smul_ip]
  simp only [ip_sum, ip_smul, gram, mul_sum]
  have e (i : Fin n) :
      (∑ j ∈ S, ∑ l, y i * (y j * (w l * (c l i * c l j + s l i * s l j)))) =
      ∑ l, ∑ j ∈ S, y i * (y j * (w l * (c l i * c l j + s l i * s l j))) :=
    sum_comm
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  simp only [rayEnergy, pow_two, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- No nonnegative mixture of the listed modes can beat a common strict
Rayleigh certificate. The probe masses can absorb their individual
normalization denominators. -/
theorem Stable.mode_upper (h : Stable a t) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1)
    (c s : Fin k → Fin n → ℝ)
    (gram : ∀ i j, ip (a i) (a j) = ∑ l, w l * (c l i * c l j + s l i * s l j))
    (B : Fin r → Sites n) (hc : ∀ j, (B j).card = m)
    (v : Fin r → Fin n → ℝ) (p : Fin r → ℝ) (hp : ∀ j, 0 ≤ p j)
    (u : ℝ)
    (cert : ∀ l, (∑ j, p j * rayEnergy (c l) (s l) (B j) (v j)) <
                      u * (∑ j, p j * (∑ i ∈ B j, v j i ^ 2))) :
    t < u := by
  let b := ∑ j, p j * (∑ i ∈ B j, v j i ^ 2)
  have hn : 0 ≤ b :=
    sum_nonneg fun j _ => mul_nonneg (hp j) (sum_nonneg fun i _ => sq_nonneg _)
  have hpos : ∃ l, 0 < w l := by
    by_contra! h0
    have hle : (∑ i, w i) ≤ 0 := sum_nonpos fun i _ => h0 i
    rw [hw1] at hle
    norm_num at hle
  have test : t * b ≤ ∑ l, w l * ∑ j, p j * rayEnergy (c l) (s l) (B j) (v j) := by
    unfold b
    rw [mul_sum]
    conv_rhs =>
      simp only [mul_sum]
      rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [mul_left_comm]
    have d := h.synthesis (hc j) (v j)
    rw [paired_gram w c s gram] at d
    refine (mul_le_mul_of_nonneg_left d (hp j)).trans (le_of_eq ?_)
    rw [mul_sum]
    exact sum_congr rfl fun l _ => mul_left_comm _ _ _
  have strict : t*b < u*b := by
    apply test.trans_lt
    calc
      _ < ∑ l, w l * (u*b) := by
        apply sum_lt_sum
        · exact fun l _ => mul_le_mul_of_nonneg_left (cert l).le (hw l)
        · obtain ⟨l,hl⟩ := hpos
          exact ⟨l,mem_univ _,mul_lt_mul_of_pos_left (cert l) hl⟩
      _ = _ := by rw [← sum_mul,hw1,one_mul]
  exact lt_of_mul_lt_mul_right strict hn

/-- The same translated dependence at every starting label controls the
squared score after arbitrary nonzero row weights. No Fourier analysis
is needed once the coefficient identities are available. -/
theorem Stable.translated_ratio (h : Stable a t)
    (hu : ∀ i, sq (a i) ≤ 1) (hne : 0 < n)
    (B : Fin n → Sites n) (hc : ∀ j, (B j).card = m)
    (i : Fin n → Fin n) (hi : ∀ j, i j ∈ B j)
    (d : Fin n → ℝ) (hd : ∀ j, d j ≠ 0) (z : ℝ)
    (relation : ∀ j, z * d j = d (i j) * ip (dual a (B j) (i j)) (a j)) :
    t * z ^ 2 ≤ 1 := by
  have ne : (univ : Sites n).Nonempty := ⟨⟨0,hne⟩,mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => d j ^ 2) ne
  have hbound : t * ip (dual a (B j) (i j)) (a j) ^ 2 ≤ 1 := by
    apply le_trans _ ((h.coeff_bound (hc j) (a j)).trans (hu j))
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    exact single_le_sum (fun l _ => sq_nonneg (ip (dual a (B j) l) (a j))) (hi j)
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (hd j))
  calc
    _ = t * (z * d j)^2 := by ring
    _ = (t * ip (dual a (B j) (i j)) (a j)^2) * d (i j)^2 := by rw [relation]; ring
    _ ≤ 1 * d (i j)^2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    _ ≤ 1 * d j ^ 2 := mul_le_mul_of_nonneg_left (hj _ (mem_univ _)) zero_le_one

#print axioms CriticalFrames.Geometry.Stable.synthesis
#print axioms CriticalFrames.Geometry.paired_gram
#print axioms CriticalFrames.Geometry.Stable.mode_upper
#print axioms CriticalFrames.Geometry.Stable.translated_ratio
end CriticalFrames.Geometry
