import Adjacent

/-! Averaging a dual estimate over all symbol columns. The common row
labels are arbitrary. Each column can apply its own permutation preserving
the weights, and can be reversed. -/

namespace Balance.Adjacent
open Finset

abbrev R := Fin 88

def goal (z : ℤ) := 2610*z + 2*min z 0

def quota (Z : R → R → ℤ) : ℤ := ∑ i, ∑ j, goal (Z i j)

private lemma price_pair {K z D : ℤ} (h₁ : -2*K ≤ z) (h₂ : z ≤ 4*K)
    (ev : ∃ x : ℤ, D = 2*x) :
    3 * (goal z - z * D) ≤ K * slack (3*D - 88 * (88+1)) := by
  obtain ⟨x,hx⟩ := ev
  unfold goal slack
  by_cases hd : D ≤ 2610
  · have hz : 3*D - 88*(88+1) ≤ 0 := by omega
    rw [abs_of_nonpos hz]
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hd), min_le_right z 0]
  have hd' : 2612 ≤ D := by omega
  have hz : 0 ≤ 3*D - 88*(88+1) := by omega
  rw [abs_of_nonneg hz]
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hd'), min_le_left z 0]

private lemma ordered_slack (P : Layout 88) : (24 : ℤ) ∣ P.totalSlack := by
  let f (i j : R) := if i < j then slack (P.centered i j) else 0
  have h (i j : R) : (if j = i then 0 else slack (P.centered i j)) = f i j + f j i := by
    have sym : P.centered j i = P.centered i j := by
      unfold Layout.centered
      rw [P.symmetric j i]
    rcases lt_trichotomy i j with hl|he|hr
    · simp [f, hl, not_lt.mpr hl.le, hl.ne']
    · subst j; simp [f]
    · simp [f, hr, not_lt.mpr hr.le, hr.ne, sym]
  have dv : (12 : ℤ) ∣ ∑ i, ∑ j, f i j := by
    refine dvd_sum fun i _ => dvd_sum fun j _ => ?_
    unfold f
    split
    · obtain ⟨x,hx⟩ := P.even_distance i j
      unfold slack Layout.centered
      rw [abs_eq_max_neg]
      omega
    · exact dvd_zero _
  unfold Layout.totalSlack
  simp_rw [h, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  change (2 * 12 : ℤ) ∣ (∑ i : R, ∑ j : R, f i j) + (∑ i : R, ∑ j : R, f i j)
  rw [← two_mul]
  exact mul_dvd_mul (dvd_refl (2 : ℤ)) dv

private lemma rearrange (e : Equiv.Perm R) (a : R → R → ℤ) :
    ∑ i, ∑ j, a (e i) (e j) = ∑ i, ∑ j, a i j := by
  have rw' (i : R) : ∑ j, a (e i) (e j) = ∑ j, a (e i) j := Equiv.sum_comp e _
  simp_rw [rw']
  exact Equiv.sum_comp e (fun i => ∑ j, a i j)

def Off (P : Layout 88) (r t : R) := if t = r then (0 : ℤ) else slack (P.centered r t)

theorem dual (P : Layout 88) (labels : Equiv.Perm R) (f : Equiv.Perm R)
    (Z : R → R → ℤ) (K : ℤ) (p : ℕ → ℤ)
    (k : 0 < K) (hs : ∀ i j, Z i j = Z j i)
    (hd : ∀ i, Z i i = 0) (hw : ∀ i j, -2*K ≤ Z i j ∧ Z i j ≤ 4*K)
    (hc : 11*(quota Z - 88 * cap Z (fun i => (f i).val) p) > 88*170*K)
    (h : ∀ s, ∃ (e g : Equiv.Perm R), Close f g ∧
      (∀ i j, Z (e i) (e j) = Z i j) ∧
      ∀ i j, |((P.pos (labels (e i)) s).val : ℤ) - (P.pos (labels (e j)) s).val| =
             |((g i).val : ℤ) - (g j).val|) :
    4*(88 : ℚ)*87/9 + 228 ≤ P.imbalance := by
  let C := cap Z (fun i => (f i).val) p
  let y (s i : R) := (P.pos (labels i) s).val
  have per (s : R) : score Z (y s) ≤ C := by
    obtain ⟨e,g,hfg,he,hy⟩ := h s
    have eq : score Z (y s) = score Z (fun i => (g i).val) := by
      unfold score
      rw [← rearrange e (fun i j => Z i j * |((y s i : ℕ) : ℤ) - y s j|)]
      dsimp only [y]
      simp_rw [he, hy]
    rw [eq]
    exact price hfg hs p
  let S := ∑ i, ∑ j, Z i j * P.D (labels i) (labels j)
  have ss : S ≤ 88 * C := by
    have lhs : S = ∑ s, score Z (y s) := by
      unfold S Layout.D score
      simp_rw [mul_sum]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [lhs]
    simpa using (sum_le_sum (s := (univ : Finset R)) (fun s _ => per s))
  have pq (i j : R) :
      3 * (goal (Z i j) - Z i j * P.D (labels i) (labels j)) ≤
        K * Off P (labels i) (labels j) := by
    unfold Off
    split
    · rename_i eq
      obtain rfl := labels.injective eq
      simp [hd, goal]
    · exact price_pair (hw i j).1 (hw i j).2 (P.even_distance _ _)
  have ps : 3*(quota Z - S) ≤ K * P.totalSlack := by
    change 3*(quota Z - S) ≤ K * ∑ i, ∑ j, Off P i j
    rw [← rearrange labels (Off P)]
    unfold quota S
    simp_rw [← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pq i j
  have rr : 4080 * K < K * P.totalSlack := by
    change 11 * (quota Z - 88 * C) > _ at hc
    linarith only [hc, ss, ps]
  rw [mul_comm 4080] at rr
  have low := lt_of_mul_lt_mul_left rr (le_of_lt k)
  have divi := ordered_slack P
  have hrest := P.slack_identity
  have hj : 10892 ≤ P.triple := by omega
  unfold Layout.imbalance
  have hq : (10892 : ℚ) ≤ P.triple := by exact_mod_cast hj
  linarith

end Balance.Adjacent
