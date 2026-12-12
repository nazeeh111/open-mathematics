import GTZ.Strict

/-!
An unconditional witness for sharpness. In an orthonormal coordinate
system, the columns are proportional to (1,-1,0,0,0,0), (1,1,-2,0,0,0)
and (1,1,1,√5,√5,√5). The last three rows coincide. All ordered triples
of distinct indices are tested in exact integer arithmetic.
-/
noncomputable section
namespace GTZ
namespace Sharp
open Matrix

def frame (a b c d : ℝ) : Rows := ![
  ![a,b,c], ![-a,b,c], ![0,-2*b,c],
  ![0,0,d], ![0,0,d], ![0,0,d]]

structure Factors (a b c d : ℝ) : Prop where
  h1 : a^2 = 1/2
  h2 : b^2 = 1/6
  h3 : c^2 = 1/18
  h4 : d^2 = 5/18

variable {a b c d : ℝ}

theorem six_sum (f : Fin 6 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 1600000 in
theorem isometry (h : Factors a b c d) : (frame a b c d)ᵀ * frame a b c d = 1 :=
  Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j
    all_goals simp [mul_apply, six_sum, frame, transpose_apply, one_apply]
    all_goals linarith only [h.h1,h.h2,h.h3,h.h4]

def top : Split := finSumFinEquiv

theorem lower (h : Factors a b c d) : Bound (frame a b c d) :=
  ⟨top,fun x =>
    have hb : energy (bottomRows (frame a b c d) top *ᵥ x) = 3 * d^2 * (x 2)^2 := by
      change energy (![![0,0,d], ![0,0,d], ![0,0,d]] *ᵥ x) = _
      simp only [energy,mulVec,dotProduct,Fin.sum_univ_three]
      simp
      ring
    have e := split_energy _ (isometry h) top x
    have he : energy x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp only [energy,dotProduct,Fin.sum_univ_three,pow_two]
    by
      rw [h.h4] at hb
      linarith only [e, he, hb, sq_nonneg (x 0), sq_nonneg (x 1)]⟩

/-- Each witness prescribes the first three output coordinates Ux.
The remaining three coordinates coincide. -/
def witness : Fin 7 → Fin 3 → ℤ := ![
  ![1,1,1], ![-5,1,1], ![1,-5,1], ![1,1,-5],
  ![0,1,-1], ![1,0,-1], ![1,-1,0]]

def total (w : Fin 3 → ℤ) : ℤ := w 0 + w 1 + w 2
def norm9 (w : Fin 3 → ℤ) : ℤ :=
  9*((w 0)^2 + (w 1)^2 + (w 2)^2) + 15*(total w)^2

def weight (w : Fin 3 → ℤ) (i : Fin 6) : ℤ :=
  if h : i.val < 3 then 9*(w ⟨i.val,h⟩)^2 else 5*(total w)^2

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem all_triples : ∀ i j k : Fin 6, i ≠ j → j ≠ k → k ≠ i →
    ∃ t, 0 < norm9 (witness t) ∧
      6*(weight (witness t) i + weight (witness t) j + weight (witness t) k) ≤
        norm9 (witness t) := by decide +kernel

def input (a b c : ℝ) (w : Fin 3 → ℤ) : V :=
  ![a * ((w 0:ℝ) - w 1), b * ((w 0:ℝ) + w 1 - 2*w 2), 6*c*(total w:ℝ)]

theorem input_norm (h : Factors a b c d) (w : Fin 3 → ℤ) :
    9 * energy (input a b c w) = (norm9 w:ℝ) := by
  simp [energy,input,dotProduct,Fin.sum_univ_three,norm9,total]
  ring_nf
  rw [h.h1,h.h2,h.h3]
  ring

theorem output (h : Factors a b c d) (w : Fin 3 → ℤ) :
    frame a b c d *ᵥ input a b c w =
      ![(w 0:ℝ), w 1, w 2, 6*c*d*total w, 6*c*d*total w, 6*c*d*total w] := by
  funext i
  fin_cases i <;> simp [frame,mulVec,dotProduct,Fin.sum_univ_three,input]
  all_goals simp only [total, Int.cast_add]
  all_goals ring_nf
  all_goals simp only [h.h1,h.h2,h.h3]
  all_goals ring

theorem output_weight (h : Factors a b c d) (w : Fin 3 → ℤ) (i : Fin 6) :
    9 * ((frame a b c d *ᵥ input a b c w) i)^2 = (weight w i:ℝ) := by
  rw [output h w]
  have hm : 9 * (6*c*d*(total w:ℝ))^2 = ((5*(total w)^2:ℤ):ℝ) := by
    simp only [mul_pow,h.h3,h.h4,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring
  fin_cases i <;> first | exact hm | simp [weight]

theorem top_energy (h : Factors a b c d) (w : Fin 3 → ℤ) (π : Split) :
    9 * energy (topRows (frame a b c d) π *ᵥ input a b c w) =
      ((weight w (π (.inl 0)) + weight w (π (.inl 1)) + weight w (π (.inl 2)) : ℤ):ℝ) :=
  let y := frame a b c d *ᵥ input a b c w
  have eq : topRows (frame a b c d) π *ᵥ input a b c w =
      fun i => y (π (.inl i)) := rfl
  by
    rw [eq]
    simp only [Int.cast_add,energy,dotProduct,Fin.sum_univ_three, mul_add]
    simp only [← pow_two,y,output_weight h]

theorem upper (h : Factors a b c d) : ¬ Strict (frame a b c d) :=
  fun he => he.elim fun π hp =>
    have ne : ∀ i j : Fin 3, i ≠ j → π (.inl i) ≠ π (.inl j) :=
      fun _ _ hij eq => hij (Sum.inl.inj (π.injective eq))
    (all_triples _ _ _ (ne 0 1 (by decide)) (ne 1 2 (by decide)) (ne 2 0 (by decide))).elim
      fun t ht =>
        let w := witness t
        have hi := input_norm h w
        have ho := top_energy h w π
        have hn : input a b c w ≠ 0 := fun eq => by
          have hpos := Int.cast_pos (R := ℝ) |>.mpr (show 0 < norm9 w from ht.1)
          rw [← hi,eq] at hpos
          simp [energy] at hpos
        have test := Int.cast_le (R := ℝ) |>.mpr ht.2
        by
          rw [Int.cast_mul,Int.cast_ofNat,← ho,← hi] at test
          linarith only [hp _ hn,test]

theorem exact_example : ∃ U : Rows, Uᵀ * U = 1 ∧ Bound U ∧ ¬ Strict U :=
  have h : Factors (Real.sqrt (1/2)) (Real.sqrt (1/6)) (Real.sqrt (1/18)) (Real.sqrt (5/18)) :=
    ⟨Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)⟩
  ⟨_,isometry h,lower h,upper h⟩

end Sharp
end GTZ
