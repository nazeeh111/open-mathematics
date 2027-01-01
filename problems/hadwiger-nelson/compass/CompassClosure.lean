import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Basic

/-!
# Constructible points by intersections of unit circles

The only geometric operation is to take a common point of the unit
circles about two distinct known points. The initial right angle
itself arises in one round from the opposite corners 0 and 1 + i.
-/

noncomputable section
namespace PlaneSix.UnitCompass
open Complex
open scoped ComplexConjugate

/-- Points obtained in finitely many unit-circle steps. -/
inductive Built : ℂ → Prop
  | zero : Built 0
  | one : Built 1
  | north : Built I
  | meet {a b z : ℂ} : Built a → Built b → a ≠ b →
      ‖z - a‖ = 1 → ‖z - b‖ = 1 → Built z

lemma norm_one {z : ℂ} (h : normSq z = 1) : ‖z‖ = 1 := by
  have he := (Complex.sq_norm z).trans h
  rcases sq_eq_one_iff.mp he with h' | h'
  · exact h'
  · linarith [norm_nonneg z]

/-- An isometry carrying the three seeds into the closure preserves it. -/
lemma transport (f : ℂ → ℂ)
    (hf : ∀ a b, ‖f a - f b‖ = ‖a - b‖)
    (h₀ : Built (f 0)) (h₁ : Built (f 1)) (hi : Built (f I))
    {x : ℂ} (hx : Built x) : Built (f x) := by
  induction hx with
  | zero => exact h₀
  | one => exact h₁
  | north => exact hi
  | @meet a b z _ _ ne ha hb ia ib =>
    have hn : f a ≠ f b := by
      intro eq
      apply ne
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      rw [← hf, eq, sub_self, norm_zero]
    exact .meet ia ib hn ((hf z a).trans ha) ((hf z b).trans hb)

/-- The positively oriented turn by sixty degrees. -/
private def e : ℂ := ⟨1/2, √3/2⟩

lemma three_sq : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)

private lemma e_norm : ‖e‖ = 1 := by
  apply norm_one
  rw [normSq_apply]
  dsimp [e]
  nlinarith [three_sq]

private lemma e_diff : ‖e - 1‖ = 1 := by
  apply norm_one
  rw [normSq_apply]
  simp only [e, sub_re, sub_im, one_re, one_im]
  nlinarith [three_sq]

private lemma e_cube : e * (e * e) = -1 := by
  apply Complex.ext <;> simp only [e, mul_re, mul_im, neg_re, neg_im, one_re, one_im]
  · nlinarith [three_sq]
  · linear_combination -(√3 / 8) * three_sq

/-- Three successive equilateral triangles reflect a unit neighbour. -/
lemma reflect_unit {a b : ℂ} (ha : Built a) (hb : Built b)
    (hab : ‖b - a‖ = 1) : Built (a + (a - b)) := by
  let f (z : ℂ) := a + e * (z - a)
  have step {z : ℂ} (hz : Built z) (h : ‖z - a‖ = 1) :
      Built (f z) ∧ ‖f z - a‖ = 1 := by
    have ne : a ≠ z := by
      intro he
      rw [he, sub_self, norm_zero] at h
      exact zero_ne_one h
    have k : ‖f z - a‖ = 1 := by
      dsimp [f]
      rw [add_sub_cancel_left, norm_mul, e_norm, h, one_mul]
    refine ⟨.meet ha hz ne k ?_, k⟩
    rw [show f z - z = (e - 1) * (z - a) by dsimp [f]; ring,
        norm_mul, e_diff, h, one_mul]
  obtain ⟨hc, uc⟩ := step hb hab
  obtain ⟨hd, ud⟩ := step hc uc
  have ht := (step hd ud).1
  rw [show f (f (f b)) = a + (a - b) from by
    calc
      _ = a + (e * (e * e)) * (b - a) := by dsimp [f]; ring
      _ = _ := by rw [e_cube]; ring] at ht
  exact ht

private lemma neg_unit {u : ℂ} (hu : Built u) (nu : ‖u‖ = 1) : Built (-u) := by
  simpa using reflect_unit Built.zero hu (by simpa using nu)

private lemma add_units {u v : ℂ} (hu : Built u) (hv : Built v)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) : Built (u+v) := by
  by_cases h : u = v
  · subst v
    simpa using reflect_unit hu Built.zero (by simpa using nu)
  · exact .meet hu hv h (by rw [add_sub_cancel_left, nv]) (by rw [add_sub_cancel_right, nu])

lemma Built.neg {x : ℂ} (hx : Built x) : Built (-x) :=
  transport (fun z => -z) (by intro a b; rw [neg_sub_neg, norm_sub_rev])
    (by simpa using Built.zero) (neg_unit .one (by simp)) (neg_unit .north norm_I) hx

lemma Built.conjugate {x : ℂ} (hx : Built x) : Built (conj x) :=
  transport (fun z => conj z) (by intro a b; rw [← map_sub, norm_conj])
    (by simpa using Built.zero) (by simpa using Built.one)
    (by simpa using Built.north.neg) hx

private lemma translate {x : ℂ} (hx : Built x) (h₁ : Built (x+1))
    (hi : Built (x+I)) {y : ℂ} (hy : Built y) : Built (x+y) :=
  transport (fun z => x+z) (by intro a b; rw [add_sub_add_left_eq_sub])
    (by simpa using hx) h₁ hi hy

private lemma translate_unit {x y : ℂ} (hx : Built x) (nx : ‖x‖ = 1)
    (hy : Built y) : Built (x+y) :=
  translate hx (add_units hx .one nx (by simp)) (add_units hx .north nx norm_I) hy

lemma Built.add {x y : ℂ} (hx : Built x) (hy : Built y) : Built (x+y) :=
  translate hx (by rw [add_comm]; exact translate_unit .one (by simp) hx)
    (by rw [add_comm]; exact translate_unit .north norm_I hx) hy

lemma Built.sub {x y : ℂ} (hx : Built x) (hy : Built y) : Built (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

private lemma rotate {x : ℂ} (hx : Built x) (nx : ‖x‖ = 1)
    (hi : Built (x*I)) {y : ℂ} (hy : Built y) : Built (x*y) :=
  transport (fun z => x*z) (by intro a b; rw [← mul_sub, norm_mul, nx, one_mul])
    (by simpa using Built.zero) (by simpa using hx) hi hy

lemma Built.quarter {x : ℂ} (hx : Built x) : Built (I*x) :=
  rotate .north norm_I (by rw [I_mul_I]; exact Built.one.neg) hx

private lemma rotate_unit {x y : ℂ} (hx : Built x) (nx : ‖x‖ = 1)
    (hy : Built y) : Built (x*y) :=
  rotate hx nx (by rw [mul_comm]; exact hx.quarter) hy

lemma Built.mul {x y : ℂ} (hx : Built x) (hy : Built y) : Built (x*y) := by
  induction hx with
  | zero => simpa using Built.zero
  | one => simpa using hy
  | north => exact hy.quarter
  | @meet a b z ha hb ne ua ub ia _ =>
    have delta := (Built.meet ha hb ne ua ub).sub ha
    rw [show z*y = (z-a)*y + a*y by ring]
    exact (rotate_unit delta ua hy).add ia

lemma built_root_three : Built (↑(√3 : ℝ)) := by
  have he : Built e := .meet .zero .one zero_ne_one (by simpa using e_norm) e_diff
  have h : (↑(√3 : ℝ) : ℂ) = - (I * ((e+e)-1)) := by
    apply Complex.ext <;> simp [e]
    ring
  rw [h]
  exact ((he.add he).sub .one).quarter.neg

/-- A real coordinate known exactly, as a point of the real axis. -/
def Known (x : ℝ) := Built (↑x)

lemma knownZero : Known 0 := by simpa [Known] using Built.zero
lemma knownOne : Known 1 := by simpa [Known] using Built.one

lemma Known.add {x y : ℝ} (hx : Known x) (hy : Known y) : Known (x+y) := by
  unfold Known at *
  rw [ofReal_add]
  exact hx.add hy

lemma Known.sub {x y : ℝ} (hx : Known x) (hy : Known y) : Known (x-y) := by
  unfold Known at *
  rw [ofReal_sub]
  exact hx.sub hy

lemma Known.mul {x y : ℝ} (hx : Known x) (hy : Known y) : Known (x*y) := by
  unfold Known at *
  rw [ofReal_mul]
  exact hx.mul hy

lemma Known.neg {x : ℝ} (hx : Known x) : Known (-x) := by
  simpa using knownZero.sub hx

lemma Known.pow {x : ℝ} (hx : Known x) (n : ℕ) : Known (x^n) := by
  induction n with
  | zero => simpa using knownOne
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma knownNat (n : ℕ) : Known n := by
  induction n with
  | zero => simpa using knownZero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add knownOne

lemma knownTwo : Known 2 := by simpa using knownNat 2
lemma knownFour : Known 4 := by simpa using knownNat 4
lemma knownTwelve : Known 12 := by simpa using knownNat 12

/-- The perpendicular offset of an intersection when the centres are 0 and 2t. -/
lemma Known.height {t : ℝ} (ht : Known t) (h : 0 ≤ 1-t^2) :
    Known (√(1-t^2)) := by
  by_cases hz : t=0
  · simpa [hz] using knownOne
  let u : ℝ := √(1-t^2)
  let p : ℂ := ⟨t,u⟩
  have us : u^2 = 1-t^2 := Real.sq_sqrt h
  have kt := knownTwo.mul ht
  have hp : Built p := by
    refine .meet .zero kt ?_ ?_ ?_
    · exact Ne.symm (ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hz))
    · rw [sub_zero]
      apply norm_one
      rw [normSq_apply]
      dsimp [p]
      nlinarith
    · apply norm_one
      rw [normSq_apply]
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, p]
      nlinarith
  change Built (u : ℂ)
  rw [show (u : ℂ) = -(I * (p-t)) by apply Complex.ext <;> simp [p]]
  exact (hp.sub ht).quarter.neg

/-- Scale a positive real into (1,2) by a known multiplier. No division
in the constructed ring is used. -/
lemma scale_into {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, Known r ∧ 1 < a*r ∧ a*r < 2 := by
  let b : ℝ := 2 - √3
  have hb : Known b := knownTwo.sub built_root_three
  have bp : 0 < b := by
    dsimp [b]
    nlinarith [three_sq, Real.sqrt_nonneg (3 : ℝ)]
  have bl : b < 1 := by
    dsimp [b]
    nlinarith [three_sq, Real.sqrt_nonneg (3 : ℝ)]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr ha) bl
  let d := a * b^n
  have dp : 0 < d := mul_pos ha (pow_pos bp n)
  have dl : d < 1 := by
    dsimp [d]
    rw [mul_comm]
    exact (lt_div_iff₀ ha).mp hn
  let k : ℕ := ⌊1/d⌋₊
  have low : 1 < ((k:ℝ)+1)*d := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one _)
  have high : (k:ℝ)*d ≤ 1 :=
    (le_div_iff₀ dp).mp (Nat.floor_le (one_div_pos.mpr dp).le)
  refine ⟨((k:ℝ)+1)*b^n, ((knownNat k).add knownOne).mul (hb.pow n), ?_⟩
  rw [show a*(((k:ℝ)+1)*b^n) = ((k:ℝ)+1)*d by dsimp [d]; ring]
  exact ⟨low, by linarith⟩

/-- Perpendicular displacement in units of the separation of the centres. -/
def offset (d : ℂ) := √((normSq d)⁻¹ - 1/4)

/-- Every nonzero displacement of length at most two is a sum of
two unit vectors, each an intersection of the prescribed circles. -/
lemma split_unit (z : ℂ) (nz : z ≠ 0) (bd : normSq z ≤ 4) :
    ∃ p q : ℂ, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ p+q=z := by
  have dp := normSq_pos.mpr nz
  have h : 0 ≤ (normSq z)⁻¹ - 1/4 := by
    rw [← one_div, sub_nonneg]
    exact (div_le_div_iff₀ (by norm_num) dp).mpr (by linarith)
  have he : offset z ^ 2 = (normSq z)⁻¹ - 1/4 := Real.sq_sqrt h
  let w : ℂ := ⟨1/2,offset z⟩
  have hw : normSq w = (normSq z)⁻¹ := by
    rw [normSq_apply]
    dsimp [w]
    nlinarith
  refine ⟨z*w,z*(conj w),?_,?_,?_⟩
  · apply norm_one
    rw [normSq_mul, hw, mul_inv_cancel₀ dp.ne']
  · apply norm_one
    rw [normSq_mul, normSq_conj, hw, mul_inv_cancel₀ dp.ne']
  · rw [← mul_add, add_conj]
    dsimp [w]
    norm_num

/-- A formula covering both intersections, including a double root. -/
lemma intersection_formula {a b p : ℂ} (ne : a ≠ b)
    (ha : ‖p-a‖ = 1) (hb : ‖p-b‖ = 1) :
    p = a + (b-a) * ⟨1/2,offset (b-a)⟩ ∨
    p = a + (b-a) * ⟨1/2,-offset (b-a)⟩ := by
  let d := b-a
  let w := (p-a)/d
  have hd : d ≠ 0 := sub_ne_zero.mpr ne.symm
  have nd := (normSq_pos.mpr hd).ne'
  have pw : w*d = p-a := div_mul_cancel₀ _ hd
  have aw : normSq w * normSq d = 1 := by
    rw [← normSq_mul, pw, normSq_eq_norm_sq, ha, one_pow]
  have bw : normSq (w-1) * normSq d = 1 := by
    rw [← normSq_mul, sub_mul, pw, one_mul,
        show p-a-d=p-b by dsimp [d]; ring, normSq_eq_norm_sq, hb, one_pow]
  have re : w.re = 1/2 := by
    have diff := mul_right_cancel₀ nd (aw.trans bw.symm)
    simp only [normSq_apply, sub_re, one_re, sub_im, one_im] at diff
    nlinarith
  have hi : w.im^2 = (normSq d)⁻¹ - 1/4 := by
    have hs : normSq w = (normSq d)⁻¹ := by
      rw [← one_div, eq_div_iff nd]
      exact aw
    rw [← hs, normSq_apply, re]
    ring
  have h : offset (b-a) = |w.im| := by
    change √((normSq d)⁻¹-1/4) = _
    rw [← hi, Real.sqrt_sq_eq_abs]
  have hp : p = a + (b-a) * w := by
    rw [mul_comm, pw, add_sub_cancel]
  rw [h]
  rcases le_total 0 w.im with pos | neg
  · left
    rw [abs_of_nonneg pos, ← re]
    exact hp
  · right
    rw [abs_of_nonpos neg, neg_neg, ← re]
    exact hp

def children (a b : ℂ) := {p : ℂ | a ≠ b ∧ ‖p-a‖ = 1 ∧ ‖p-b‖ = 1}

def stage : ℕ → Set ℂ
  | 0 => {0, 1 + I}
  | n+1 => stage n ∪ ⋃ a ∈ stage n, ⋃ b ∈ stage n, children a b

lemma finite_children (a b : ℂ) : (children a b).Finite := by
  apply (Set.Finite.insert (a+(b-a)*(⟨1/2,offset (b-a)⟩ : ℂ))
    (Set.finite_singleton (a+(b-a)*(⟨1/2,-offset (b-a)⟩ : ℂ)))).subset
  intro p h
  exact intersection_formula h.1 h.2.1 h.2.2

theorem finite_stage (n : ℕ) : (stage n).Finite := by
  induction n with
  | zero => exact (Set.finite_singleton _).insert _
  | succ n ih =>
    rw [stage]
    exact ih.union (ih.biUnion (fun a _ => ih.biUnion (fun b _ => finite_children a b)))

lemma stage_mono : Monotone stage := by
  apply monotone_nat_of_le_succ
  intro n
  change stage n ⊆ stage (n+1)
  rw [stage]
  exact Set.subset_union_left

lemma step {a b p : ℂ} {n : ℕ} (ha : a ∈ stage n) (hb : b ∈ stage n)
    (ne : a ≠ b) (ua : ‖p-a‖ = 1) (ub : ‖p-b‖ = 1) : p ∈ stage (n+1) := by
  rw [stage]
  refine Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, ?_⟩⟩)
  exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, ne, ua, ub⟩⟩

/-- Squared lengths of known vectors are known even before we have division. -/
lemma Built.squared {z : ℂ} (hz : Built z) : Known (normSq z) := by
  unfold Known
  rw [← mul_conj]
  exact hz.mul hz.conjugate

/-- An inverse squared distance extracted from the intersection pair.
All division takes place in the verification of the identity. -/
theorem reflection_factor {z : ℂ} (hz : Built z) (nz : z ≠ 0) (small : normSq z ≤ 4) :
    ∃ t : ℝ, Known t ∧ t * normSq z = 4 * z.im^2 := by
  obtain ⟨p,q,up,uq,h⟩ := split_unit z nz small
  have bp : Built p := .meet .zero hz nz.symm (by simpa using up)
    (by rw [← h, show p-(p+q) = -q by ring, norm_neg, uq])
  have bq : Built q := .meet .zero hz nz.symm (by simpa using uq)
    (by rw [← h, show q-(p+q) = -p by ring, norm_neg, up])
  have cp : p * conj p = 1 := by rw [mul_conj, normSq_eq_norm_sq, up]; norm_num
  have cq : q * conj q = 1 := by rw [mul_conj, normSq_eq_norm_sq, uq]; norm_num
  have k : (p*q-1)*conj z = z-conj z := by
    rw [← h, map_add]
    linear_combination q * cp + p * cq
  refine ⟨normSq (p*q-1), ((bp.mul bq).sub .one).squared, ?_⟩
  calc
    _ = normSq ((p*q-1)*conj z) := by rw [normSq_mul, normSq_conj]
    _ = normSq (z-conj z) := by rw [k]
    _ = 4 * z.im^2 := by simp [normSq_apply]; ring

lemma inverse_pos {a : ℝ} (ha : Known a) (pos : 0 < a) : Known (a⁻¹) := by
  obtain ⟨r, hr, low, high⟩ := scale_into (a:=12*a) (mul_pos (by norm_num) pos)
  let x := 12*a*r
  have hx : Known x := (knownTwelve.mul ha).mul hr
  have xl : 1 < x := low
  have xh : x < 2 := high
  have offset_nonneg : 0 ≤ 1-(2-x)^2 := by nlinarith
  let y : ℝ := √(1-(2-x)^2)
  have ks : Known y := (knownTwo.sub hx).height offset_nonneg
  let z : ℂ := ⟨y,√3⟩
  have hz : Built z := by
    rw [← re_add_im z]
    exact Built.add ks (Built.mul built_root_three .north)
  have length : normSq z = x*(4-x) := by
    rw [normSq_apply]
    dsimp only [z]
    have ys : y^2 = 1-(2-x)^2 := Real.sq_sqrt offset_nonneg
    nlinarith [three_sq]
  have nz : z ≠ 0 := normSq_pos.mp (by rw [length]; nlinarith)
  obtain ⟨t,ht,val⟩ := reflection_factor hz nz (by rw [length]; nlinarith)
  change t * normSq z = 4 * (√3 : ℝ)^2 at val
  rw [length,three_sq] at val
  have eq : t * r * (4-x) = a⁻¹ := by
    rw [← one_div, eq_div_iff pos.ne']
    have relation : t * (12*a*r*(4-x)) = 12 := by
      change t * (x*(4-x)) = 12
      linarith
    linear_combination relation / 12
  rw [← eq]
  exact (ht.mul hr).mul (knownFour.sub hx)

theorem Known.inv {a : ℝ} (ha : Known a) : Known (a⁻¹) := by
  rcases lt_trichotomy a 0 with neg | zero | pos
  · simpa using (inverse_pos ha.neg (neg_pos.mpr neg)).neg
  · simpa [zero] using knownZero
  · exact inverse_pos ha pos

lemma Known.div {a b : ℝ} (ha : Known a) (hb : Known b) : Known (a/b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.inv

theorem Known.sqrt {a : ℝ} (ha : Known a) (pa : 0 ≤ a) : Known (√a) := by
  let t := (1-a)/(1+a)
  have kt : Known t := (knownOne.sub ha).div (knownOne.add ha)
  have pos : 0 < 1+a := by linarith
  have lo : -1 ≤ t := (le_div_iff₀ pos).mpr (by linarith)
  have hi : t ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have nt : 0 ≤ 1-t^2 := by nlinarith
  have eq : √(1-t^2) * ((1+a)/2) = √a := by
    have hn : 0 ≤ √(1-t^2) * ((1+a)/2) :=
      mul_nonneg (Real.sqrt_nonneg _) (div_nonneg pos.le (by norm_num))
    rw [← abs_of_nonneg hn, ← Real.sqrt_sq_eq_abs, mul_pow, Real.sq_sqrt nt]
    congr 1
    dsimp only [t]
    field_simp
    ring
  rw [← eq]
  exact (kt.height nt).mul ((knownOne.add ha).div knownTwo)

/-- The real constructibles, presented by their formation rules. -/
inductive Rad : ℝ → Prop
  | zero : Rad 0
  | one : Rad 1
  | add {a b : ℝ} : Rad a → Rad b → Rad (a+b)
  | sub {a b : ℝ} : Rad a → Rad b → Rad (a-b)
  | mul {a b : ℝ} : Rad a → Rad b → Rad (a*b)
  | inv {a : ℝ} : Rad a → Rad (a⁻¹)
  | sqrt {a : ℝ} : Rad a → 0 ≤ a → Rad (√a)

lemma Rad.known {a : ℝ} (ha : Rad a) : Known a := by
  induction ha with
  | zero => exact knownZero
  | one => exact knownOne
  | add _ _ ia ib => exact ia.add ib
  | sub _ _ ia ib => exact ia.sub ib
  | mul _ _ ia ib => exact ia.mul ib
  | inv _ ia => exact ia.inv
  | sqrt _ pos ia => exact ia.sqrt pos

lemma Rad.neg {x : ℝ} (hx : Rad x) : Rad (-x) := by
  simpa using Rad.zero.sub hx

private lemma rad_two : Rad 2 := by
  rw [show (2:ℝ)=1+1 by norm_num]
  exact Rad.one.add Rad.one

private lemma rad_half : Rad (1/2) := by
  rw [one_div]
  exact rad_two.inv

lemma Rad.root {x : ℝ} (hx : Rad x) : Rad (√x) := by
  rcases le_total 0 x with pos | neg
  · exact hx.sqrt pos
  · rw [Real.sqrt_eq_zero_of_nonpos neg]
    exact .zero

/-- The plane over the constructible real field. -/
def Point (z : ℂ) : Prop := Rad z.re ∧ Rad z.im

lemma Point.add {x y : ℂ} (hx : Point x) (hy : Point y) : Point (x+y) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩

lemma Point.sub {x y : ℂ} (hx : Point x) (hy : Point y) : Point (x-y) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

lemma Point.mul {x y : ℂ} (hx : Point x) (hy : Point y) : Point (x*y) :=
  ⟨(hx.1.mul hy.1).sub (hx.2.mul hy.2), (hx.1.mul hy.2).add (hx.2.mul hy.1)⟩

lemma Point.offset_rad {x : ℂ} (hx : Point x) : Rad (offset x) := by
  have hn : Rad (normSq x) := by
    rw [normSq_apply]
    exact (hx.1.mul hx.1).add (hx.2.mul hx.2)
  have four : Rad 4 := by
    rw [show (4:ℝ)=2+2 by norm_num]
    exact rad_two.add rad_two
  unfold offset
  rw [one_div]
  exact (hn.inv.sub four.inv).root

lemma Point.built {p : ℂ} (hp : Point p) : Built p := by
  rw [← re_add_im p]
  exact Built.add hp.1.known (Built.mul hp.2.known .north)

lemma Built.point {p : ℂ} (hp : Built p) : Point p := by
  induction hp with
  | zero => exact ⟨.zero,.zero⟩
  | one => exact ⟨.one,.zero⟩
  | north => exact ⟨.zero,.one⟩
  | @meet a b z _ _ ne ha hb ia ib =>
    have d := ib.sub ia
    rcases intersection_formula ne ha hb with sol | sol
    · rw [sol]
      exact ia.add (d.mul ⟨rad_half,d.offset_rad⟩)
    · rw [sol]
      exact ia.add (d.mul ⟨rad_half,d.offset_rad.neg⟩)

private lemma diag_ne : (0:ℂ) ≠ 1+I := by
  intro h
  have := congrArg Complex.re h
  simp at this

private lemma corner_one : (1:ℂ) ∈ stage 1 := by
  apply step (n:=0) (a:=0) (b:=1+I) (by simp [stage]) (by simp [stage]) diag_ne
  · simp
  · rw [show (1:ℂ)-(1+I) = -I by ring, norm_neg, norm_I]

private lemma corner_north : I ∈ stage 1 := by
  apply step (n:=0) (a:=0) (b:=1+I) (by simp [stage]) (by simp [stage]) diag_ne
  · simp
  · rw [show I-(1+I) = -1 by ring, norm_neg]; simp

lemma Built.reached {p : ℂ} (hp : Built p) : ∃ n, p ∈ stage n := by
  induction hp with
  | zero => exact ⟨0, by simp [stage]⟩
  | one => exact ⟨1, corner_one⟩
  | north => exact ⟨1, corner_north⟩
  | @meet a b z _ _ ne ha hb ia ib =>
    obtain ⟨n,hn⟩ := ia
    obtain ⟨m,hm⟩ := ib
    exact ⟨max n m+1,step (stage_mono (le_max_left _ _) hn)
      (stage_mono (le_max_right _ _) hm) ne ha hb⟩

lemma stage_built {p : ℂ} {n : ℕ} (hp : p ∈ stage n) : Built p := by
  induction n generalizing p with
  | zero =>
    rw [stage, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact .zero
    · exact Built.one.add .north
  | succ n ih =>
    rw [stage, Set.mem_union] at hp
    rcases hp with prev | next
    · exact ih prev
    · simp only [Set.mem_iUnion] at next
      obtain ⟨a,ha,b,hb,ne,ua,ub⟩ := next
      exact .meet (ih ha) (ih hb) ne ua ub

/-- Two fixed points and intersections of equal unit circles generate precisely
the plane over the constructible real field. -/
theorem two_centres (p : ℂ) : (∃ n, p ∈ stage n) ↔ Rad p.re ∧ Rad p.im := by
  constructor
  · rintro ⟨n,h⟩
    exact (stage_built h).point
  · intro hp
    exact (Point.built hp).reached

lemma common_stage (V : Finset ℂ) (hp : ∀ p ∈ V, Point p) :
    ∃ n, ∀ p ∈ V, p ∈ stage n := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p V _ ih =>
    obtain ⟨n,hn⟩ := (hp p (Finset.mem_insert_self _ _)).built.reached
    obtain ⟨m,hm⟩ := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
    refine ⟨max n m, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | prev
    · exact stage_mono (le_max_left _ _) hn
    · exact stage_mono (le_max_right _ _) (hm q prev)

/-- Any obstruction on constructible points eventually persists throughout
the sequence. The hypothesis is the external finite-test input, not an axiom. -/
theorem eventual_obstruction (k : ℕ)
    (witness : ∃ V : Finset ℂ, (∀ p ∈ V, Point p) ∧
      ∀ c : (↥V) → Fin k, ∃ x y : ↥V, ‖x.val-y.val‖=1 ∧ c x=c y) :
    ∃ n, ∀ m ≥ n, ∀ c : (↥(stage m)) → Fin k,
      ∃ x y : ↥(stage m), ‖x.val-y.val‖=1 ∧ c x = c y := by
  obtain ⟨V,hp,bad⟩ := witness
  obtain ⟨n,hn⟩ := common_stage V hp
  refine ⟨n, ?_⟩
  intro m nm c
  let f : (↥V) → ↥(stage m) := fun x => ⟨x.val,stage_mono nm (hn x.val x.property)⟩
  obtain ⟨x,y,d,e⟩ := bad (fun x => c (f x))
  exact ⟨f x,f y,d,e⟩

#print axioms finite_stage
#print axioms two_centres
#print axioms eventual_obstruction

end PlaneSix.UnitCompass
