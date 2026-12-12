import GTZ.Spectral

/-! Enclosure facts over the reals, before outward rounding. -/
namespace GTZ

/-- Upper bound for a squared minor, retaining both alternatives. -/
theorem upper_cut {q a b c A B H C : ℝ} (h : Admissible q a b c)
    (ha : a ≤ A) (hb : B ≤ b) (hh : b ≤ H) (hc : c ≤ C) :
    q ≤ max ((25*A-5*B+C)/125) (min (5*A) (2*H)/50) :=
  h.elim (fun h₁ => le_max_of_le_left (by linarith only [ha,hb,hc,h₁]))
    fun h₂ => le_max_of_le_right
      ((le_div_iff₀ (by norm_num : (0 : ℝ) < 50)).mpr
        (le_min (by linarith only [h₂.1,ha]) (by linarith only [h₂.2,hh])))

/-- Negative slack is impossible when the second branch has been excluded.
The last two bounds control each individual summand's displacement too. -/
theorem slack_cut {q a b c L A B H C : ℝ} (h : Admissible q a b c)
    (hl : L ≤ q) (ha : a ≤ A) (hb : B ≤ b) (hh : b ≤ H) (hc : c ≤ C)
    (exclude : min (5*A) (2*H) < 50*L) :
    let δ := 25*A - 5*B + C - 125*L
    0 ≤ δ ∧ A - a ≤ δ/25 ∧ b - B ≤ δ/5 :=
  have hd : 125*q - 25*a + 5*b - c ≤ 0 :=
    h.resolve_right (fun h₂ => not_le_of_gt exclude
      (le_min (by linarith only [hl,ha,h₂.1]) (by linarith only [hl,hh,h₂.2])))
  ⟨by linarith only [hd,hl,ha,hb,hc],
   by linarith only [hd,hl,hb,hc],
   by linarith only [hd,hl,ha,hc]⟩

/-- Bound a single nonnegative displacement by the sum of displacements. -/
theorem summand_cut {ι : Type} [Fintype ι] (u v : ι → ℝ) (h : ∀ i, u i ≤ v i)
    (j : ι) : v j - u j ≤ (∑ i, v i) - ∑ i, u i :=
  (Finset.single_le_sum (f := fun i => v i - u i)
    (fun i _ => sub_nonneg.mpr (h i)) (Finset.mem_univ j)).trans
      (Finset.sum_sub_distrib).le

/-- The square-interval lift retains every possible sign. Inputs are
in numerator units. The lemma allows any correctly outward rounded roots. -/
theorem square_lift {x a b l h : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hl : l^2 ≤ x^2) (hh : x^2 ≤ h^2)
    (hh0 : 0 ≤ h) :
    -h ≤ x ∧ x ≤ h ∧ (-l < a → l ≤ x) ∧ (b < l → x ≤ -l) :=
  have hx : |x| ≤ h := (sq_le_sq.mp hh).trans (abs_of_nonneg hh0).le
  have hlx := (le_abs_self _).trans (sq_le_sq.mp hl)
  have hd : l ≤ x ∨ l ≤ -x := le_max_iff.mp (show l ≤ max x (-x) by
    simpa only [abs_eq_max_neg] using hlx)
  ⟨(abs_le.mp hx).1, (abs_le.mp hx).2,
    fun h₁ => hd.resolve_right (fun h₂ => by linarith only [h₁,h₂,ha]),
    fun h₁ => by linarith only [hd.resolve_left (fun h₂ => by linarith only [h₁,h₂,hb])]⟩

/-- Closed bisection includes the common boundary in both children. -/
theorem closed_cut {x a b : ℝ} (hx : a ≤ x ∧ x ≤ b) (m : ℝ) :
    (a ≤ x ∧ x ≤ m) ∨ (m ≤ x ∧ x ≤ b) :=
  (le_total x m).elim (fun h => Or.inl ⟨hx.1,h⟩) (fun h => Or.inr ⟨h,hx.2⟩)

private theorem linear_range {x a b k l h : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (ha : l ≤ a*k ∧ a*k ≤ h) (hb : l ≤ b*k ∧ b*k ≤ h) :
    l ≤ x*k ∧ x*k ≤ h :=
  (le_total 0 k).elim
    (fun hp => ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 hp),
      (mul_le_mul_of_nonneg_right hx.2 hp).trans hb.2⟩)
    (fun hn => ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 hn),
      (mul_le_mul_of_nonpos_right hx.1 hn).trans ha.2⟩)

theorem product_range {x y a b c d l h : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hac : l ≤ a*c ∧ a*c ≤ h) (had : l ≤ a*d ∧ a*d ≤ h)
    (hbc : l ≤ b*c ∧ b*c ≤ h) (hbd : l ≤ b*d ∧ b*d ≤ h) :
    l ≤ x*y ∧ x*y ≤ h :=
  have hc := linear_range hx hac hbc
  have hd := linear_range hx had hbd
  have hyx := linear_range (k := x) hy (mul_comm x c ▸ hc) (mul_comm x d ▸ hd)
  mul_comm y x ▸ hyx

end GTZ
