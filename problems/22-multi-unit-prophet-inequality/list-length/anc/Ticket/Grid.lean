import Ticket.Ratio

/-! Exact upper and lower tests for the two-slot, three-draw ratio on
a prescribed uniform grid. The policy cutoffs need not be grid points. -/
namespace Prophet58.Ticket.Grid
noncomputable section
open MeasureTheory Set Threshold IID Height
open scoped ENNReal
set_option maxHeartbeats 1300000

variable (Z : Sample)

theorem discrete (t : ℝ) :
    ∃ i ≤ Z.size, freq Z.law t = (i:ℝ)/Z.size := by
  classical
  let S := (Finset.range Z.size).filter fun i => t < Z.atoms i
  refine ⟨S.card,?_,?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  change (initial Z.atoms Z.size Z.size).real {x | t < x} = _
  rw [Measure.real,initial,Measure.finset_sum_apply]
  have h : ∀ i : ℕ, (ENNReal.ofReal (1/(Z.size:ℝ)) • Measure.dirac (Z.atoms i))
      {x | t < x} = if t < Z.atoms i then ENNReal.ofReal (1/(Z.size:ℝ)) else 0 := by
    intro i
    simp [Measure.smul_apply,Measure.dirac_apply,indicator]
  simp only [h,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    mul_one_div,ENNReal.toReal_ofReal (by positivity)]

def cover (p q x : ℝ) :=
  min p x + p*(min q x + (1-q)*x) + (1-p)*(2*x)

variable {r p q : ℝ} {l : ℕ}

theorem policy (F : Law) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    Integrable (fun t => cover p q (freq F t)) heights ∧
      (∫ t, cover p q (freq F t) ∂heights) ≤ online F 3 2 := by
  have a := row_value F 2 1 hp.1 (sub_nonneg.mpr hp.2)
  have b := row_value F 1 0 hq.1 (sub_nonneg.mpr hq.2)
  have eq (u : ℝ) (hu : 0 ≤ u) :
      (fun t => layer (freq F t) u (1-u)) = portion F u := by
    funext t
    rw [layer,portion,max_eq_left hu,show u+(1-u)=1 by ring,mul_one]
  rw [eq p hp.1,show p+(1-p)=1 by ring,one_mul,online_full F 2 2 le_rfl] at a
  rw [eq q hq.1,show q+(1-q)=1 by ring,one_mul,online_full F 1 1 le_rfl,
      show online F 1 0 = 0 by rfl,mul_zero,add_zero,Nat.cast_one,one_mul] at b
  let f := portion F p
  let g := fun t => portion F q t + (1-q)*freq F t
  let j := fun t => 2*freq F t
  have h : (fun t => cover p q (freq F t)) =
      (fun t => f t + p*g t + (1-p)*j t) := by
    funext t
    simp only [cover,f,g,j,portion,max_eq_left hp.1,max_eq_left hq.1]
  have u : Integrable f heights := part_int F p
  have v := (freq_int F).const_mul (1-q)
  have w : Integrable g heights := (part_int F q).add v
  have y : Integrable j heights := (freq_int F).const_mul 2
  have z : Integrable (fun t => f t + p*g t) heights := u.add (w.const_mul p)
  rw [h]
  refine ⟨z.add (y.const_mul (1-p)),?_⟩
  rw [integral_add z (y.const_mul (1-p)),integral_add u (w.const_mul p),
    integral_const_mul,integral_const_mul]
  unfold f g j
  rw [integral_add (part_int F q) v,integral_const_mul,integral_const_mul,freq_mean]
  norm_num only [Nat.cast_ofNat] at a
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left b hp.1)) le_rfl).trans a

theorem three (x : ℝ) : Beta.capped x 3 2 = 3*x-x^3 := by
  norm_num [Beta.capped]
  ring

theorem lower (hs : Z.size = l) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (test : ∀ i ≤ l, let x := (i:ℝ)/l; r*(3*x-x^3) ≤ cover p q x) : r ≤ score 2 3 Z.law := by
  rw [score_eq (by decide : 2 ≤ 3),le_div_iff₀
    (prophet_pos Z.law (by decide : 1 ≤ 2) (by decide : 2 ≤ 3))]
  obtain ⟨a,b⟩ := policy Z.law hp hq
  rw [prophet,← integral_const_mul]
  refine (integral_mono ((prophet_integrable Z.law 3 2).const_mul r) a ?_).trans b
  intro t
  obtain ⟨i,hi,h⟩ := discrete Z t
  rw [hs] at hi h
  dsimp only
  rw [three,h]
  exact test i hi

def listInf (l : ℕ) :=
  sInf (range fun D : {Z : Sample // Z.size=l} => score 2 3 D.val.law)

theorem exact_value (hs : Z.size = l) (hu : score 2 3 Z.law ≤ r)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (test : ∀ i ≤ l, let x := (i:ℝ)/l; r*(3*x-x^3) ≤ cover p q x) : listInf l = r := by
  have h (D : {Z : Sample // Z.size=l}) : r ≤ score 2 3 D.val.law :=
    lower D.val D.property hp hq test
  have b : ∀ x ∈ range (fun D : {Z : Sample // Z.size=l} => score 2 3 D.val.law),
      r ≤ x := by rintro _ ⟨D,rfl⟩; exact h D
  apply le_antisymm
  · exact (csInf_le ⟨r,b⟩ (mem_range_self (⟨Z,hs⟩ : {Z : Sample // Z.size=l}))).trans hu
  exact le_csInf ⟨_,⟨Z,hs⟩,rfl⟩ b

end
end Prophet58.Ticket.Grid
