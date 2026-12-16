import GTZ.Dual
import GTZ.Rigidity
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
A uniform local argument. Besides the nine cofactor formulas, use three
rearrangements and two off-diagonal row expansions. The latter replace
the two-small-entry subcase in the paper. All arguments are over ℝ.
-/
noncomputable section
namespace GTZ

structure Rule where
  g : Index
  k : Index
  a : Index
  b : Index
  c : Index
  d : Index

/-- Each row encodes |p_g p_k| = |p_a p_b ± p_c p_d|. -/
def rules : Fin 14 → Rule := ![
  ⟨11,0,5,9,6,8⟩, ⟨12,0,6,7,4,9⟩, ⟨13,0,4,8,5,7⟩,
  ⟨14,0,3,8,2,9⟩, ⟨15,0,1,9,3,7⟩, ⟨16,0,2,7,1,8⟩,
  ⟨17,0,2,6,3,5⟩, ⟨18,0,3,4,1,6⟩, ⟨19,0,1,5,2,4⟩,
  ⟨4,2,1,5,19,0⟩, ⟨7,2,1,8,16,0⟩, ⟨9,1,3,7,15,0⟩,
  ⟨12,3,6,15,9,18⟩, ⟨13,2,5,16,8,19⟩]

abbrev Rule.active (z : Rule) (r : IVec) : Prop :=
  r z.k ≠ 0 ∧ r z.a ≠ 0 ∧ r z.b ≠ 0 ∧ r z.c ≠ 0 ∧ r z.d ≠ 0 ∧
  r z.a * r z.b = r z.c * r z.d

def Rule.holds (z : Rule) (p : Vector20) : Prop :=
  |p z.g * p z.k| = |p z.a * p z.b - p z.c * p z.d| ∨
  |p z.g * p z.k| = |p z.a * p z.b + p z.c * p z.d|

abbrev Pattern (r : IVec) : Prop :=
  r 0 = 576 ∧ r 10 = 0 ∧
  (∀ i, r i ≠ 0 → 225 ≤ r i ∧ r i ≤ 576) ∧
  (∀ i, r i = 0 → i ≠ 10 → ∃ j : Fin 14, (rules j).g = i ∧ (rules j).active r) ∧
  ((r 11 = 0 ∧ r 12 = 0 ∧ r 13 = 0) ∨ (r 17 = 0 ∧ r 18 = 0 ∧ r 19 = 0))

structure Laws (p : Vector20) : Prop where
  one : p 0 = 1
  cof : ∀ j, (rules j).holds p
  first : p 10 = p 1 * p 11 + p 2 * p 12 + p 3 * p 13
  last : p 10 = p 7 * p 17 + p 8 * p 18 + p 9 * p 19

structure Region (r : IVec) (p : Vector20) : Prop where
  box : ∀ i, |p i| ≤ 1
  large : ∀ i, r i ≠ 0 → 3/5 < |p i|
  small : ∀ i, r i = 0 → |p i| ≤ 1/400
  tests : ∀ i, r i ≠ 0 → scoreAt (fun j => p j ^ 2) i ≤ 0

def mag (x : ℤ) := Real.sqrt ((x : ℝ) / 576)

theorem mag_bounds {x : ℤ} (h : 225 ≤ x ∧ x ≤ 576) :
    3/5 < mag x ∧ mag x ≤ 1 ∧ mag x ^ 2 = (x : ℝ)/576 :=
  have hl : (225 : ℝ) ≤ x := by exact_mod_cast h.1
  have hu : (x : ℝ) ≤ 576 := by exact_mod_cast h.2
  ⟨(Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3/5)).mpr (by linarith only [hl]),
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [hu]⟩,
    Real.sq_sqrt (by linarith only [hl])⟩

theorem mag_prod {x y z w : ℤ} (hx : 225 ≤ x) (hz : 225 ≤ z)
    (h : x * y = z * w) : mag x * mag y = mag z * mag w :=
  have h₁ : (225 : ℝ) ≤ x := by exact_mod_cast hx
  have h₂ : (225 : ℝ) ≤ z := by exact_mod_cast hz
  have h₃ : (x : ℝ) * y = (z : ℝ) * w := by exact_mod_cast h
  calc
    _ = Real.sqrt (((x : ℝ)/576) * (y/576)) :=
      (Real.sqrt_mul (by linarith only [h₁] : (0 : ℝ) ≤ x/576) _).symm
    _ = Real.sqrt (((z : ℝ)/576) * (w/576)) := congrArg Real.sqrt
      (by linarith only [h₃])
    _ = _ := Real.sqrt_mul (by linarith only [h₂]) _

def ActiveClose (r : IVec) (p : Vector20) (E : ℝ) :=
  ∀ i, r i ≠ 0 → abs (|p i| - mag (r i)) ≤ E

theorem active_close {r : IVec} {p : Vector20} {t : ℝ}
    (pat : Pattern r) (nearby : Region r p)
    (close : ∀ i, r i ≠ 0 → |p i ^ 2 - (r i : ℝ) / 576| ≤ 11 * t^2) :
    ActiveClose r p (10*t^2) :=
  fun i hi =>
    have hm := mag_bounds (pat.2.2.1 i hi)
    active_estimate (nearby.large i hi) hm.1 (by rw [hm.2.2]; exact close i hi)

theorem small_rule {g k u v z E : ℝ} (hg : |g| ≤ 1/400)
    (ha : 3/5 < |k|) (hb : |k| ≤ 1) (hu : 9/25 ≤ |u|)
    (hx : abs (|u|-z) ≤ 2*E) (hy : abs (|v|-z) ≤ 2*E)
    (law : |g*k| = |u-v| ∨ |g*k| = |u+v|) : |g| ≤ 7*E :=
  have h₁ : |g*k| ≤ |u| :=
    (congrArg abs (mul_comm _ _)).le.trans ((bounded_term hb hg).trans
      ((by norm_num : (1 : ℝ)/400 ≤ 9/25).trans hu))
  have h₂ : |g*k| ≤ 4*E := law.elim
    (fun e => e.le.trans (small_cofactor (e.ge.trans h₁) hx hy))
    fun e =>
      have e' := e.trans (congrArg abs (sub_neg_eq_add u v)).symm
      have hn : abs (|-v| - z) ≤ 2*E := by simpa only [abs_neg] using hy
      e'.le.trans (small_cofactor (e'.ge.trans h₁) hx hn)
  have h₃ := (mul_le_mul_of_nonneg_left ha.le (abs_nonneg g)).trans
    ((abs_mul _ _).symm.le.trans h₂)
  by linarith only [h₃, abs_nonneg g]

theorem by_rule {r : IVec} {p : Vector20} {E : ℝ} {z : Rule}
    (pat : Pattern r) (reg : Region r p) (close : ActiveClose r p E)
    (small : r z.g = 0) (h : z.active r) (law : z.holds p) :
    |p z.g| ≤ 7*E :=
  have ha := h.2.1
  have hb := h.2.2.1
  have hc := h.2.2.2.1
  have hd := h.2.2.2.2.1
  have hm := mag_prod (pat.2.2.1 _ ha).1 (pat.2.2.1 _ hc).1 h.2.2.2.2.2
  have hu := product_estimate (close _ ha) (close _ hb) (reg.box _)
    ((abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (mag_bounds (pat.2.2.1 _ hb)).2.1)
  have hv := product_estimate (close _ hc) (close _ hd) (reg.box _)
    ((abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (mag_bounds (pat.2.2.1 _ hd)).2.1)
  have hmin : 9/25 ≤ |p z.a * p z.b| :=
    calc
      _ = (3/5 : ℝ)*(3/5) := by norm_num
      _ ≤ _ := (mul_le_mul (reg.large _ ha).le (reg.large _ hb).le
        (by norm_num) (abs_nonneg _)).trans (abs_mul _ _).symm.le
  small_rule (reg.small _ small) (reg.large _ h.1) (reg.box _) hmin hu (hm.symm ▸ hv) law

theorem missing_bound {r : IVec} {p : Vector20} {E : ℝ}
    (pat : Pattern r) (hp : Laws p) (reg : Region r p)
    (close : ActiveClose r p E) (hE : 0 ≤ E) (i : Index) (hi : r i = 0) :
    |p i| ≤ 30*E :=
  have small : ∀ j, r j = 0 → j ≠ 10 → |p j| ≤ 10*E :=
    fun j hj hn =>
      (pat.2.2.2.1 j hj hn).elim fun l h =>
        have eq : r (rules l).g = 0 := (congrArg r h.1).trans hj
        have b := by_rule pat reg close eq h.2 (hp.cof l)
        (congrArg (fun k => |p k|) h.1.symm).le.trans
          (b.trans (by linarith only [hE]))
  if he : i = 10 then
    (congrArg (fun k => |p k|) he).le.trans (pat.2.2.2.2.elim
      (fun h => (congrArg abs hp.first).le.trans
        (small_determinant (reg.box 1) (small 11 h.1 (by decide))
          (reg.box 2) (small 12 h.2.1 (by decide))
          (reg.box 3) (small 13 h.2.2 (by decide))))
      fun h => (congrArg abs hp.last).le.trans
        (small_determinant (reg.box 7) (small 17 h.1 (by decide))
          (reg.box 8) (small 18 h.2.1 (by decide))
          (reg.box 9) (small 19 h.2.2 (by decide))))
  else (small i hi he).trans (by linarith only [hE])

/-- The local result forces exact equality, including all the inactive coordinates. -/
theorem local_rigidity {r : IVec} {p : Vector20} {P N : Table}
    (pat : Pattern r) (pos : Checked r P 1) (neg : Checked r N (-1))
    (hp : Laws p) (reg : Region r p) :
    ∀ i, p i ^ 2 = (r i : ℝ) / 576 :=
  let S := Finset.univ.filter (fun i => r i = 0)
  have hS : S.Nonempty := ⟨10, Finset.mem_filter.mpr ⟨Finset.mem_univ _,pat.2.1⟩⟩
  (Finset.exists_max_image S (fun i => |p i|) hS).elim fun k h =>
    let t := |p k|
    have hk : r k = 0 := (Finset.mem_filter.mp h.1).2
    have small : ∀ i, r i = 0 → p i ^ 2 ≤ t^2 :=
      fun i hi => sq_le_sq.mpr ((h.2 i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hi⟩)).trans (le_abs_self t))
    have test : ActiveTest r (fun j => p j^2) t :=
      ⟨by simp [hp.one], fun i => sq_nonneg _, small, reg.tests⟩
    have cl := local_linear pos neg pat.1 test
    have b := missing_bound pat hp reg (active_close pat reg cl)
      (mul_nonneg (by norm_num) (sq_nonneg t)) k hk
    have ht : t = 0 := vanish (abs_nonneg _) (reg.small k hk) b
    fun i =>
      if hi : r i = 0 then
        have hz : p i^2 ≤ 0 := by simpa [ht] using small i hi
        (le_antisymm hz (sq_nonneg _)).trans (by simp [hi])
      else
        have he : abs (p i ^ 2 - (r i : ℝ)/576) ≤ 0 := by simpa [ht] using cl i hi
        sub_eq_zero.mp (abs_nonpos_iff.mp he)

/-- Raw chart coordinates, with signed cofactors in row-major order. -/
structure Coordinates (p : Vector20) : Prop where
  one : p 0 = 1
  c11 : p 11 = p 5 * p 9 - p 6 * p 8
  c12 : p 12 = p 6 * p 7 - p 4 * p 9
  c13 : p 13 = p 4 * p 8 - p 5 * p 7
  c21 : p 14 = p 3 * p 8 - p 2 * p 9
  c22 : p 15 = p 1 * p 9 - p 3 * p 7
  c23 : p 16 = p 2 * p 7 - p 1 * p 8
  c31 : p 17 = p 2 * p 6 - p 3 * p 5
  c32 : p 18 = p 3 * p 4 - p 1 * p 6
  c33 : p 19 = p 1 * p 5 - p 2 * p 4
  det : p 10 = p 1 * p 11 + p 2 * p 12 + p 3 * p 13

theorem Coordinates.last {p : Vector20} (h : Coordinates p) :
    p 10 = p 7 * p 17 + p 8 * p 18 + p 9 * p 19 := by
  rw [h.det, h.c11, h.c12, h.c13, h.c31, h.c32, h.c33]
  ring

set_option maxHeartbeats 2000000 in
theorem Coordinates.laws {p : Vector20} (h : Coordinates p) : Laws p :=
  ⟨h.one, fun j => by
    have first (i : Index) {x : ℝ} (hx : p i = x) : |p i * p 0| = |x| :=
      congrArg abs ((congrArg (fun z => p i * z) h.one).trans ((mul_one _).trans hx))
    fin_cases j
    · exact Or.inl (first (11 : Index) h.c11)
    · exact Or.inl (first (12 : Index) h.c12)
    · exact Or.inl (first (13 : Index) h.c13)
    · exact Or.inl (first (14 : Index) h.c21)
    · exact Or.inl (first (15 : Index) h.c22)
    · exact Or.inl (first (16 : Index) h.c23)
    · exact Or.inl (first (17 : Index) h.c31)
    · exact Or.inl (first (18 : Index) h.c32)
    · exact Or.inl (first (19 : Index) h.c33)
    · exact Or.inl (congrArg abs (show p 4 * p 2 = p 1 * p 5 - p 19 * p 0 by
        rw [h.c33, h.one]; ring))
    · exact Or.inr (congrArg abs (show p 7 * p 2 = p 1 * p 8 + p 16 * p 0 by
        rw [h.c23, h.one]; ring))
    · exact Or.inr (congrArg abs (show p 9 * p 1 = p 3 * p 7 + p 15 * p 0 by
        rw [h.c22, h.one]; ring))
    · exact Or.inr ((congrArg abs (show p 12 * p 3 = -(p 6 * p 15 + p 9 * p 18) by
        rw [h.c12, h.c22, h.c32]; ring)).trans (abs_neg _))
    · exact Or.inr ((congrArg abs (show p 13 * p 2 = -(p 5 * p 16 + p 8 * p 19) by
        rw [h.c13, h.c23, h.c33]; ring)).trans (abs_neg _))
  , h.det, h.last⟩

end GTZ
