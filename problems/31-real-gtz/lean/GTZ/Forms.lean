import GTZ.Axes

/-!
Recover signs from the squared coordinates. All three arrays have a
nonzero first row and second column. These five entries determine the
row and column signs on the remaining support.
-/
noncomputable section
namespace GTZ

inductive Template
  | a
  | b
  | c

namespace Template

def ref : Template → IVec
  | .a => refA
  | .b => refB
  | .c => refC

def smallRoot := Real.sqrt (5/9)
def middleRoot := Real.sqrt (5/8)
def largeRoot := Real.sqrt (45/64)

/-- The entries from 1 to 9 are the chart itself, read by rows. -/
def values : Template → Vector20
  | .a =>
    let s := smallRoot
    ![1, s,s,s, s,s,s, s,s,s, 0, 0,0,0, 0,0,0, 0,0,0]
  | .b =>
    let b := middleRoot
    ![1, 1,1,1, 0,b,b, 0,b,b, 0, 0,0,0, 0,b,-b, 0,-b,b]
  | .c =>
    let b := middleRoot
    let c := largeRoot
    ![1, c,c,b, c,c,b, b,b,0, 0, -(b^2),b^2,0, b^2,-(b^2),0, 0,0,0]

theorem is_model (t : Template) : Model t.ref :=
  match t with
  | .a => Or.inl rfl
  | .b => Or.inr (Or.inl rfl)
  | .c => Or.inr (Or.inr rfl)

theorem of_model {r : IVec} (h : Model r) : ∃ t : Template, r = t.ref :=
  h.elim (fun e => ⟨.a,e⟩) fun g => g.elim (fun e => ⟨.b,e⟩) (fun e => ⟨.c,e⟩)

set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

theorem valid (t : Template) : Coordinates t.values := by
  cases t <;> constructor
  all_goals simp [values,pow_two]
  all_goals ring

theorem powers (t : Template) : ∀ i, t.values i ^ 2 = (t.ref i:ℝ) / 576 := by
  have hs : smallRoot ^ 2 = 5/9 := Real.sq_sqrt (by norm_num)
  have hb : middleRoot ^ 2 = 5/8 := Real.sq_sqrt (by norm_num)
  have hc : largeRoot ^ 2 = 45/64 := Real.sq_sqrt (by norm_num)
  intro i
  cases t <;> fin_cases i
  all_goals norm_num [values,ref,refA,refB,refC,neg_sq,hs,hb,hc]

theorem nonnegative (t : Template) (i j : Fin 3) : 0 ≤ t.values (ix i j) := by
  cases t <;> fin_cases i <;> fin_cases j
  all_goals first | exact le_rfl | exact zero_le_one | exact Real.sqrt_nonneg _

theorem support (t : Template) :
    t.ref 2 ≠ 0 ∧ (t.ref 4 = 0 ∨ t.ref 19 = 0) ∧
      (t.ref 6 = 0 ∨ t.ref 17 = 0) ∧ (t.ref 7 = 0 ∨ t.ref 16 = 0) ∧
      (t.ref 9 = 0 ∨ t.ref 14 = 0) := by cases t <;> decide +kernel

end Template

def polarity (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem polarity_sq (a : ℝ) : polarity a ^ 2 = 1 := by
  unfold polarity
  split <;> norm_num

theorem polarity_mul (a : ℝ) : polarity a * a = |a| :=
  if h : 0 ≤ a then by rw [polarity,if_pos h,one_mul,abs_of_nonneg h]
  else by rw [polarity,if_neg h,neg_one_mul,abs_of_neg (lt_of_not_ge h)]

theorem align_sign {a b c d : ℝ} (ha : a ≠ 0) (he : d = 0 ∨ a*d = b*c) :
    polarity b * polarity a * d * polarity c = |d| :=
  he.elim (fun z => by simp only [z,mul_zero,zero_mul,abs_zero]) fun h =>
    mul_left_cancel₀ (abs_ne_zero.mpr ha) (calc
      _ = polarity b * (a*d) * polarity c * (polarity a)^2 := by
        rw [← polarity_mul a]
        ring
      _ = |b| * |c| := by
        rw [h,polarity_sq,← polarity_mul b,← polarity_mul c]
        ring
      _ = |a| * |d| := by rw [← abs_mul,← abs_mul,h])

theorem support_rules {p : Vector20} {t : Template} (hc : Coordinates p)
    (hz : ∀ i, t.ref i = 0 → p i = 0) (i j : Fin 3) :
    p (ix i j) = 0 ∨ p 2 * p (ix i j) = p (ix i 1) * p (ix 0 j) :=
  have h := t.support.2
  by
    fin_cases i <;> fin_cases j
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact h.1.elim (fun a => Or.inl (hz 4 a)) fun b =>
        Or.inr (show p 2 * p 4 = p 5 * p 1 by
          rw [mul_comm (p 5)]; exact (sub_eq_zero.mp (hc.c33.symm.trans (hz 19 b))).symm)
    · exact Or.inr (mul_comm _ _)
    · exact h.2.1.elim (fun a => Or.inl (hz 6 a)) fun b =>
        Or.inr (show p 2 * p 6 = p 5 * p 3 by
          rw [mul_comm (p 5)]; exact sub_eq_zero.mp (hc.c31.symm.trans (hz 17 b)))
    · exact h.2.2.1.elim (fun a => Or.inl (hz 7 a)) fun b =>
        Or.inr (show p 2 * p 7 = p 8 * p 1 by
          rw [mul_comm (p 8)]; exact sub_eq_zero.mp (hc.c23.symm.trans (hz 16 b)))
    · exact Or.inr (mul_comm _ _)
    · exact h.2.2.2.elim (fun a => Or.inl (hz 9 a)) fun b =>
        Or.inr (show p 2 * p 9 = p 8 * p 3 by
          rw [mul_comm (p 8)]; exact (sub_eq_zero.mp (hc.c21.symm.trans (hz 14 b))).symm)

theorem signs_iff {p : Vector20} (hc : Coordinates p) (t : Template) :
    Signs p t.values ↔ ∀ i, p i ^ 2 = (t.ref i:ℝ)/576 :=
  ⟨fun hs i => (signs_square hc t.valid hs i).trans (t.powers i),
    fun h =>
      have hz : ∀ i, t.ref i = 0 → p i = 0 :=
        fun i e => sq_eq_zero_iff.mp (by rw [h,e,Int.cast_zero,zero_div])
      have hn : p 2 ≠ 0 :=
        fun e => t.support.1 (Int.cast_eq_zero.mp (show (t.ref 2:ℝ) = 0 from by
          have he := h 2
          rw [e] at he
          linarith only [he]))
      let u := fun i => polarity (p (ix i 1)) * polarity (p 2)
      let v := fun j => polarity (p (ix 0 j))
      ⟨u,v,fun i => by simp only [u,mul_pow,polarity_sq,one_mul],
        fun _ => polarity_sq _,fun i j =>
          have hp : |p (ix i j)| = |t.values (ix i j)| := abs_eq_abs.mpr
            (sq_eq_sq_iff_eq_or_eq_neg.mp ((h _).trans (t.powers _).symm))
          (align_sign hn (support_rules hc hz i j)).trans
            (hp.trans (abs_of_nonneg (t.nonnegative i j)))⟩⟩

end GTZ
