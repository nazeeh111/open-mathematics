import Prophet58.Ternary

/-! Two failure probabilities and a nonnegative premium. The first
column is the number of available selections. -/
namespace Prophet58.Match
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

structure Offer where
  s : ℝ
  q : ℝ
  h : ℝ
  zero_pos : 0 < q
  inside : q < s
  below : s < 1
  premium : 0 < h

namespace Offer
variable (F : Offer)

theorem pos : 0 < F.s := F.zero_pos.trans F.inside
theorem mid_pos : 0 < F.s-F.q := sub_pos.mpr F.inside
theorem high_pos : 0 < 1-F.s := sub_pos.mpr F.below

def μ : Measure ℝ :=
  ENNReal.ofReal F.q • Measure.dirac 0 +
  ENNReal.ofReal (F.s-F.q) • Measure.dirac 1 +
  ENNReal.ofReal (1-F.s) • Measure.dirac (1+F.h)

theorem mass : F.μ univ = 1 := by
  simp only [μ,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one,← ENNReal.ofReal_add F.zero_pos.le F.mid_pos.le,
    ← ENNReal.ofReal_add (add_nonneg F.zero_pos.le F.mid_pos.le) F.high_pos.le]
  rw [show F.q+(F.s-F.q)+(1-F.s)=1 by ring,ENNReal.ofReal_one]

theorem nn : ∀ᵐ x ∂F.μ, 0 ≤ x := by
  have t := F.premium
  unfold μ
  simp only [ae_add_measure_iff]
  refine ⟨⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure ?_ _⟩,
      Measure.ae_smul_measure ?_ _⟩ <;> simp
  positivity

theorem integral (f : ℝ → ℝ) : (∫ x, f x ∂F.μ) =
    F.q*f 0+(F.s-F.q)*f 1+(1-F.s)*f (1+F.h) := by
  have a := Ternary.atom_int f 0 F.q
  have b := Ternary.atom_int f 1 (F.s-F.q)
  have c := Ternary.atom_int f (1+F.h) (1-F.s)
  unfold μ
  rw [integral_add_measure (a.add_measure b) c,integral_add_measure a b]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal F.zero_pos.le,
    ENNReal.toReal_ofReal F.mid_pos.le,ENNReal.toReal_ofReal F.high_pos.le,smul_eq_mul]

def law : Law where
  μ := F.μ
  prob := ⟨F.mass⟩
  nn := F.nn
  finite := ((Ternary.atom_int _ 0 _).add_measure
    (Ternary.atom_int _ 1 _)).add_measure (Ternary.atom_int _ (1+F.h) _)
  positive := by
    rw [F.integral,mul_zero,zero_add,mul_one]
    exact add_pos F.mid_pos (mul_pos F.high_pos (add_pos one_pos F.premium))

theorem moment : mean F.law = 1+F.h-F.q-F.h*F.s := by
  change (∫ x, x ∂F.μ) = _
  rw [F.integral]
  ring

def value (n j : ℕ) := online F.law n j
def loss (j b : ℕ) := j*(1+F.h)-F.value (j+b) j

theorem bellman (n j : ℕ) :
    F.value (n+1) (j+1) =
    let A := F.value n j
    let B := F.value n (j+1)
    F.q*max A B+(F.s-F.q)*max (1+A) B+(1-F.s)*max (1+F.h+A) B := by
  unfold value
  rw [online]
  simpa only [zero_add] using F.integral
    (fun x => max (x+online F.law n j) (online F.law n (j+1)))

theorem freq_eq {t : ℝ} (ht : 0 ≤ t) :
    freq F.law t = if t < 1 then 1-F.q else if t < 1+F.h then 1-F.s else 0 := by
  change (F.μ {x | t < x}).toReal = _
  have a := not_lt.mpr ht
  by_cases g : t < 1
  · have b := g.trans (lt_add_of_pos_right 1 F.premium)
    have c := (add_nonneg F.mid_pos.le F.high_pos.le)
    simp [μ,Measure.dirac_apply,indicator,a,g,b,
      ← ENNReal.ofReal_add F.mid_pos.le F.high_pos.le,ENNReal.toReal_ofReal c]
    all_goals linarith only [F.inside,F.below]
  by_cases b : t < 1+F.h
  · simp [μ,Measure.dirac_apply,indicator,a,g,b,ENNReal.toReal_ofReal F.high_pos.le]
  simp [μ,Measure.dirac_apply,indicator,a,g,b]

theorem value_zero (n : ℕ) : F.value n 0 = 0 := by cases n <;> rfl

theorem loss_zero (b : ℕ) : F.loss 0 b = 0 := by simp [loss,value_zero]

theorem loss_full (j : ℕ) : F.loss j 0 = j*(F.q+F.h*F.s) := by
  rw [loss,value,Nat.add_zero,online_full _ _ _ le_rfl,F.moment]
  ring

theorem slot (n j : ℕ) : F.value n (j+1) ≤ 1+F.h+F.value n j := by
  induction n generalizing j with
  | zero =>
    have t := F.premium
    simp [value,online]
    positivity
  | succ n ih =>
    cases j with
    | zero =>
      rw [F.bellman]
      dsimp only
      rw [F.value_zero,F.value_zero]
      have v := ih 0
      rw [F.value_zero] at v
      have u : 1 ≤ 1+F.h := le_add_of_nonneg_right F.premium.le
      have a := mul_le_mul_of_nonneg_left
        (max_le (zero_le_one.trans u) (by linarith only [v] : F.value n (0+1) ≤ 1+F.h))
        F.zero_pos.le
      have b := mul_le_mul_of_nonneg_left
        (max_le (by linarith only [u] : 1+(0:ℝ) ≤ 1+F.h)
          (by linarith only [v] : F.value n (0+1) ≤ 1+F.h)) F.mid_pos.le
      have c := mul_le_mul_of_nonneg_left
        (max_le (by simp : 1+F.h+0 ≤ 1+F.h)
          (by linarith only [v] : F.value n (0+1) ≤ 1+F.h)) F.high_pos.le
      linarith only [a,b,c]
    | succ j =>
      have a (x : ℝ) :
          max (x+F.value n (j+1)) (F.value n (j+1+1)) ≤
            1+F.h+max (x+F.value n j) (F.value n (j+1)) := by
        apply max_le
        · linarith only [ih j,le_max_left (x+F.value n j) (F.value n (j+1))]
        · exact (ih (j+1)).trans (add_le_add le_rfl (le_max_right _ _))
      have b := a 0
      simp only [zero_add] at b
      have u := mul_le_mul_of_nonneg_left b F.zero_pos.le
      have w := mul_le_mul_of_nonneg_left (a 1) F.mid_pos.le
      have z := mul_le_mul_of_nonneg_left (a (1+F.h)) F.high_pos.le
      rw [F.bellman,F.bellman n j]
      dsimp only
      linarith only [u,w,z]

theorem income (j b : ℕ) : (j:ℝ)*mean F.law ≤ F.value (j+b) j := by
  induction b with
  | zero => rw [value,Nat.add_zero,online_full _ _ _ le_rfl]
  | succ b ih =>
    cases j with
    | zero => simp [value_zero]
    | succ j =>
      rw [Nat.add_succ (j+1) b,F.bellman]
      dsimp only
      let A := F.value (j+1+b) j
      let B := F.value (j+1+b) (j+1)
      have c := mul_le_mul_of_nonneg_left (le_max_right A B) F.zero_pos.le
      have d := mul_le_mul_of_nonneg_left (le_max_right (1+A) B) F.mid_pos.le
      have e := mul_le_mul_of_nonneg_left (le_max_right (1+F.h+A) B) F.high_pos.le
      exact ih.trans (show B ≤ _ by linarith only [c,d,e])

theorem bound (j b : ℕ) : F.value b j ≤ j*(1+F.h) := by
  induction j with
  | zero => simp [value_zero]
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith only [F.slot b j,ih]

end Offer
end
end Prophet58.Match
