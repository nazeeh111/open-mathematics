import Direct.PolyBall
import Direct.PolyProtect

/-! A threshold for the maximum of the complementary product.
If the maximum is small, protect the product and the complement.
Otherwise bounded slices control the omitted factor itself. -/

open Finset Direct.PolyFlip
noncomputable section
namespace Direct.PolySign

variable {I : Type} [Fintype I] [DecidableEq I] {D d : ℕ}
variable {p q : (I → Bool) → ℝ} {x : I → Bool}

omit [Fintype I] in
/-- The face is represented by overwriting the pinned coordinates. -/
theorem degree_pin (hp : DegreeLE d p) (S : Finset I) (x : I → Bool) :
    DegreeLE d (fun z => p (pin S x z)) := by
  simpa only [div_one] using degree_pin_div hp S x 1

theorem protect_bounded (hd : 1 ≤ d) (hp : DegreeLE d p) (hx : p x = 1)
    {A : ℝ} (hA : 0 < A) (h : ∀ z, |p z| ≤ A) :
    Protects (fun z => 0 < p z) x (96 * (d : ℝ)^2 * A) := by
  classical
  obtain ⟨w, hw, budget, cover⟩ := gap_cover hd hp x hA zero_lt_one h
  refine ⟨w, hw, by simpa using budget, ?_⟩
  intro z ne
  have bad : p z ≤ 0 :=
    le_of_not_gt (fun hpz => ne (propext (iff_of_true hpz (by simp [hx]))))
  exact cover z (by linarith)

omit [DecidableEq I] in
theorem protect_raise {u : (I → Bool) → Prop} {a b : ℝ}
    (h : Protects u x a) (he : a ≤ b) : Protects u x b := by
  obtain ⟨w, pos, cost, hit⟩ := h
  exact ⟨w, pos, cost.trans he, hit⟩

/-- When the complement is bounded on one usable face it suffices to
separate the signs of the full product and of that complement. -/
theorem small_complement (hD : 1 ≤ D) (hq : DegreeLE D q)
    (hpq : DegreeLE D (fun z => p z * q z)) (px : p x = 1) (qx : q x = 1)
    (prod : ∀ z, |p z * q z| ≤ 1) {C T : ℝ} (hT : 0 < T)
    (S : Finset I) (small : (S.card : ℝ) ≤ C)
    (sup : ∀ z, (∀ i ∈ S, z i = x i) → |q z| ≤ T) :
    Protects (fun z => 0 < p z) x (C + 96 * (D : ℝ)^2 * (T + 1)) := by
  have same : pin S x x = x := pin_eq fun _ _ => rfl
  obtain ⟨a, ha, ac, ah⟩ := protect_bounded hD (degree_pin hq S x)
    (x := x) (by simp only [same, qx]) hT (fun v => sup _ fun _ h => if_pos h)
  obtain ⟨b, hb, bc, bh⟩ := protect_bounded hD hpq (x := x)
    (by simp [px, qx]) zero_lt_one prod
  apply restore_pins small (fun i => a i + b i) (fun i => add_nonneg (ha i) (hb i))
  · rw [sum_add_distrib, mul_add]
    exact add_le_add ac bc
  intro z hz ne
  rw [sum_add_distrib]
  by_cases good : 0 < q z
  · refine (bh z ?_).trans (le_add_of_nonneg_left (sum_nonneg (fun _ _ => ha _)))
    intro eq
    have h : 0 < p z * q z := eq.mpr (by simp [px, qx])
    have h' : 0 < p z := pos_of_mul_pos_left h good.le
    exact ne (propext (iff_of_true h' (by rw [px]; norm_num)))
  · refine (ah z ?_).trans (le_add_of_nonneg_right (sum_nonneg (fun _ _ => hb _)))
    change (0 < q (pin S x z)) ≠ (0 < q (pin S x x))
    rw [pin_eq hz, same, qx]
    exact fun e => good (e.mpr zero_lt_one)


/-- Cost at an arbitrary positive cutoff T. -/
def expense (d D : ℕ) (T : ℝ) : ℝ :=
  let M := 192 * (D : ℝ)^2
  4 * d * (d + 1) * M +
    max (96 * (D : ℝ)^2 * (T+1)) (96 * (d : ℝ)^2 * (4 * (24*M)^d / T))

theorem factor_cost (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hp : DegreeLE d p) (hq : DegreeLE D q)
    (hpq : DegreeLE D (fun z => p z * q z)) (px : p x = 1) (qx : q x = 1)
    (prod : ∀ z, |p z * q z| ≤ 1) {T : ℝ} (hT : 0 < T) :
    Protects (fun z => 0 < p z) x (expense d D T) := by
  classical
  let M := 192 * (D : ℝ)^2
  have large : 10 ≤ M := by
    have a : 1 ≤ (D : ℝ) := by exact_mod_cast hD
    unfold M
    nlinarith
  have mpos : 0 < M := by linarith
  let C := 4 * (d : ℝ) * (d + 1) * M
  by_cases easy : ∃ S : Finset I, (S.card : ℝ) ≤ C ∧
      ∀ z, (∀ i ∈ S, z i = x i) → |q z| ≤ T
  · obtain ⟨S, size, sup⟩ := easy
    exact protect_raise (small_complement hD hq hpq px qx prod hT S size sup)
      (add_le_add_left (le_max_left _ _) _)
  have high (S : Finset I) (size : (S.card : ℝ) ≤ C) :
      ∃ z, (∀ i ∈ S, z i = x i) ∧ T ≤ |q z| := by
    by_contra! absent
    exact easy ⟨S, size, fun z hz => (absent z hz).le⟩
  have balls := hasBalls_of_cover hT hD hq x high prod
  have scaled := degree_const_mul T hp
  have slices := Direct.PolyPile.hasSlices hd large scaled balls
  obtain ⟨S, size, sup⟩ := normalized_return scaled x mpos.le slices
  have bnd (z) : |p (pin S x z)| ≤ 4 * (24 * M)^d / T := by
    rw [le_div_iff₀ hT, mul_comm]
    have h := sup (pin S x z) (fun _ hi => if_pos hi)
    simpa only [abs_mul, abs_of_pos hT] using h
  have pos : 0 < 4 * (24 * M)^d / T := div_pos
    (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) mpos) _)) hT
  have same : pin S x x = x := pin_eq fun _ _ => rfl
  obtain ⟨w, hw, budget, hit⟩ := protect_bounded hd (degree_pin hp S x)
    (x := x) (by simp only [same, px]) pos bnd
  refine restore_pins size w hw (budget.trans (le_max_right _ _)) ?_
  intro z hz bad
  exact hit z (by simpa only [pin_eq hz, same] using bad)

end Direct.PolySign
