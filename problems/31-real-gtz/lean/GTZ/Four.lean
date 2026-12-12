import GTZ.Result

/-!
Concrete orthonormal representatives of the four equality classes.
The row lengths are checked directly and separate the two orientations
of the nonsymmetric chart.
-/
noncomputable section
namespace GTZ
open Matrix Template

inductive Family
  | a
  | b
  | bt
  | c
  deriving DecidableEq

namespace Family

def ofTemplate : Template → Bool → Family
  | .a, _ => .a
  | .b, false => .b
  | .b, true => .bt
  | .c, _ => .c

def chartOf : Family → Mat
  | .a => block Template.a.values
  | .b => block Template.b.values
  | .bt => (block Template.b.values)ᵀ
  | .c => block Template.c.values

theorem oriented (t : Template) (f : Bool) (i j : Fin 3) :
    (ofTemplate t f).chartOf i j =
      if f then t.values (ix j i) else t.values (ix i j) := by
  cases t <;> cases f <;> fin_cases i <;> fin_cases j <;> rfl

theorem bare (t : Family) : ChartModel t.chartOf :=
  let idAxis : Axes := ⟨0,0,false,false,false⟩
  let flipped : Axes := ⟨0,0,true,false,false⟩
  have fixed (t : Family) (s : Axes) (u : Template) (h : ∀ i j, s.motion.act (signed t.chartOf) (ix i j) =
      u.values (ix i j)) : ChartModel t.chartOf :=
    ⟨s,u,fun _ => 1,fun _ => 1,fun _ => one_pow _,fun _ => one_pow _,
      fun i j => by rw [one_mul,mul_one,h]⟩
  match t with
  | .a => fixed .a idAxis .a (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
  | .b => fixed .b idAxis .b (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
  | .bt => fixed .bt flipped .b (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
  | .c => fixed .c idAxis .c (by intro i j; fin_cases i <;> fin_cases j <;> rfl)

def a0 := Real.sqrt (1/2)
def a1 := Real.sqrt (1/6)
def a2 := Real.sqrt (1/18)
def d0 := Real.sqrt (1/567)

theorem sq₀ : a0^2 = 1/2 := Real.sq_sqrt (by norm_num)
theorem sq₁ : a1^2 = 1/6 := Real.sq_sqrt (by norm_num)
theorem sq₂ : a2^2 = 1/18 := Real.sq_sqrt (by norm_num)
theorem sq₃ : d0^2 = 1/567 := Real.sq_sqrt (by norm_num)
theorem sq₄ : middleRoot^2 = 5/8 := Real.sq_sqrt (by norm_num)
theorem sq₅ : smallRoot^2 = 5/9 := Real.sq_sqrt (by norm_num)

theorem factor : largeRoot = 3*a0*middleRoot/2 :=
  have hp : 0 ≤ 3*a0*middleRoot/2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (by norm_num)
  have hs : (3*a0*middleRoot/2)^2 = 45/64 := by
    rw [div_pow,mul_pow,mul_pow,sq₀,sq₄]
    norm_num
  (congrArg Real.sqrt hs.symm).trans (Real.sqrt_sq hp)

def rows : Family → Rows
  | .a => Sharp.frame a0 a1 a2 (3*smallRoot*a2)
  | .b => ![![0,a0,-1/3],![a0,0,1/3],![-a0,0,1/3],
             ![0,a0,1/3],![0,0,2*middleRoot/3],![0,0,2*middleRoot/3]]
  | .bt =>
    let r := 2*a0/3
    let s := middleRoot*r
    ![![0,1/2,-s],![a0,0,r],![-a0,0,r],![0,1/2,-s],![0,1/2,s],![0,1/2,s]]
  | .c =>
    let t := 12*a0*middleRoot*d0
    ![![a0,0,9*d0],![-a0,0,9*d0],![0,2/3,-15*a0*d0],
      ![0,2*middleRoot/3,t],![0,2*middleRoot/3,t],![0,0,18*middleRoot*d0]]

def lengths : Family → Fin 6 → ℝ
  | .a => ![13/18,13/18,13/18,5/18,5/18,5/18]
  | .b => ![11/18,11/18,11/18,11/18,5/18,5/18]
  | .bt => ![7/18,13/18,13/18,7/18,7/18,7/18]
  | .c => ![9/14,9/14,9/14,5/14,5/14,5/14]

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

theorem isometry (t : Family) : t.rowsᵀ * t.rows = 1 := by
  cases t
  · exact Sharp.isometry ⟨sq₀,sq₁,sq₂,by
      rw [mul_pow,mul_pow,sq₂,sq₅]; norm_num⟩
  all_goals
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp [mul_apply,Sharp.six_sum,rows,transpose_apply,one_apply]
    all_goals ring_nf
    all_goals norm_num [sq₀,sq₃,sq₄]
    all_goals ring

theorem norms (t : Family) (i : Fin 6) :
    (t.rows * t.rowsᵀ) i i = t.lengths i := by
  cases t <;> fin_cases i
  all_goals simp [mul_apply,transpose_apply,Fin.sum_univ_three,rows,Sharp.frame,lengths]
  all_goals ring_nf
  all_goals norm_num [sq₀,sq₁,sq₂,sq₃,sq₄,sq₅]

theorem translated (t : Family) : bottomRows t.rows Sharp.top =
    t.chartOf * topRows t.rows Sharp.top :=
  Matrix.ext fun i j => by
    cases t <;> fin_cases i <;> fin_cases j
    all_goals simp [rows,Sharp.frame,bottomRows,topRows,Sharp.top,chartOf,block,ix,
      Template.values,finSumFinEquiv,Fin.sum_univ_three,mul_apply,factor]
    all_goals ring

theorem represents (t : Family) :
    t.rows = graph Sharp.top t.chartOf * topRows t.rows Sharp.top :=
  same_blocks _ _ Sharp.top (by rw [top_mul,top_graph,one_mul])
    (by rw [bottom_mul,bottom_graph,translated])

theorem det_top (t : Family) : (topRows t.rows Sharp.top).det ≠ 0 :=
  fun e => by
    have he := t.isometry
    rw [t.represents,transpose_mul,Matrix.mul_assoc] at he
    have hd := congrArg Matrix.det he
    rw [det_mul,det_transpose,e,zero_mul,det_one] at hd
    exact zero_ne_one hd

theorem sharp (t : Family) : Bound t.rows ∧ ¬ Strict t.rows :=
  have h : Classified t.rows := ⟨Sharp.top,t.chartOf,_,t.represents,t.det_top,t.bare⟩
  ⟨⟨Sharp.top,(classified_are_tight _ t.isometry h _ t.det_top).1⟩,
    model_not_strict _ t.isometry ((model_iff_classified _).mpr h)⟩

end Family
end GTZ
