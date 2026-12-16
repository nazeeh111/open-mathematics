import WilliamsGrid

/-! # Deleting the rank at zero
The bit `inside` includes zero. This avoids a separate case for deleting
the zero argument in formulas for a full residue system.
-/

namespace Balance.Fold
open Finset
variable {p : ℕ}

def inside (b : ℕ) (x : Fin p) : ℤ := if x.val ≤ b then 1 else 0

/-- Twice the compressed rank plus one on the nonzero arguments. -/
def compressed (b : ℕ) (x : Fin p) :=
  raw p b x.val - 2*(1-inside b x)

lemma raw_cut (b : ℕ) (hb : 2*b < p) (x : Fin p) :
    (x.val ≤ b → raw p b x.val ≤ 2*(b : ℤ)+1) ∧
    (b < x.val → 2*(b : ℤ)+3 ≤ raw p b x.val) := by
  have hx := x.isLt
  have e : (arg b x.val) % (4*p) =
      if 0 ≤ arg b x.val then arg b x.val else arg b x.val+4*p := by
    split
    · exact Int.emod_eq_of_lt ‹_› (by unfold arg; omega)
    · have eq : arg b x.val ≡ arg b x.val+4*p [ZMOD (4*(p : ℤ))] := by
        rw [Int.modEq_iff_dvd]
        simp
      change _ % _ = _ % _ at eq
      rw [eq, Int.emod_eq_of_lt]
      · unfold arg at *
        omega
      · unfold arg at *
        omega
  unfold raw radius
  rw [e]
  unfold arg
  split <;> omega

theorem removed (b : ℕ) (hb : 2*b < p) (x y : Fin p) :
    |compressed b x - compressed b y| =
      |raw p b x.val - raw p b y.val| -
      2*(inside b x + inside b y - 2*(inside b x * inside b y)) := by
  obtain ⟨ex,ex'⟩ := raw_cut b hb x
  obtain ⟨ey,ey'⟩ := raw_cut b hb y
  unfold compressed inside
  simp only [abs_eq_max_neg]
  split_ifs <;> simp only [one_mul, mul_one, zero_mul, mul_zero] <;> omega

lemma inside_sum (b : ℕ) (hb : b < p) :
    (∑ x : Fin p, inside b x) = (b : ℤ)+1 := by
  unfold inside
  rw [Fin.sum_univ_eq_sum_range (fun x => if x ≤ b then (1 : ℤ) else 0), ← sum_filter]
  have h : (range p).filter (fun x => x ≤ b) = range (b+1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [h]
  simp

variable [NeZero p]

def stretch (a : ℤ) (x : Fin p) := residue p (a*x.val)

lemma stretch_bij {a : ℤ} (ha : InvertibleSlope p a) :
    Function.Bijective (stretch (p := p) a) := by
  simpa [stretch] using affine_bij p ha 0

def reducedSum (p b : ℕ) [NeZero p] (a : ℤ) :=
  ∑ x : Fin p, |compressed b x - compressed b (stretch a x)|

theorem compression (b : ℕ) (hb : 2*b < p) {a : ℤ} (ha : InvertibleSlope p a) :
    reducedSum p b a = rawSum p b a -
      4*((b : ℤ)+1 - (∑ x : Fin p, inside b x * inside b (stretch a x))) := by
  have hs : (∑ x : Fin p, inside b (stretch a x)) = (b : ℤ)+1 := by
    rw [Fintype.sum_bijective _ (stretch_bij ha) _ (inside b) (fun x => rfl)]
    exact inside_sum b (by omega)
  have hg : (∑ x : Fin p, |raw p b x.val - raw p b (stretch a x).val|) =
      rawSum p b a := by
    unfold stretch
    simp_rw [raw_residue]
    rfl
  unfold reducedSum
  simp only [removed b hb, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [hg, hs, inside_sum b (by omega)]
  ring

lemma stretch_two_le (b : ℕ) (hb : 2*b < p) (x : Fin p) (h : x.val ≤ b) :
    (stretch 2 x).val = 2*x.val := by
  have e := residue_val p (2*x.val)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
  unfold stretch
  omega

lemma stretch_neg_val (x : Fin p) :
    (stretch (-1) x).val = if x.val = 0 then 0 else p-x.val := by
  unfold stretch
  have e := residue_val p (-1*x.val)
  have hx := x.isLt
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega
  · have h : -1*(x.val : ℤ) ≡ (p : ℤ)-x.val [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by ring⟩
    change _ % _ = _ % _ at h
    rw [h, Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega

theorem reduced_two (hp : p % 6 = 5) (b : ℕ) (hb : 2*b < p) :
    3*reducedSum p b 2 = 2*((p : ℤ)^2-1) - 12*((b : ℤ) - ↑(b/2)) := by
  have h (x : Fin p) : inside b x * inside b (stretch 2 x) = inside (b/2) x := by
    by_cases hx : x.val ≤ b
    · unfold inside
      rw [stretch_two_le b hb x hx]
      split_ifs <;> norm_num <;> omega
    · simp [inside, hx, show ¬x.val ≤ b/2 by omega]
  rw [compression b hb (slope_two hp)]
  simp_rw [h]
  rw [inside_sum (b/2) (by omega)]
  linarith [raw_two hp b]

theorem reduced_minus (htwo : InvertibleSlope p 2) (b : ℕ) (hb : 2*b < p) :
    reducedSum p b (-1) = 2*(p : ℤ)-2+4*b*(p-2-b) := by
  have hpos := NeZero.ne p
  have h (x : Fin p) : inside b x * inside b (stretch (-1) x) = inside 0 x := by
    unfold inside
    rw [stretch_neg_val]
    split_ifs <;> norm_num <;> omega
  rw [compression b hb (slope_minus (slope_one p))]
  simp_rw [h]
  rw [inside_sum 0 (by omega), raw_minus htwo _ (by omega) (by omega)]
  push_cast
  ring

end Balance.Fold
