import Cubic.IrregularLaws

/-! Sum out the leaves exactly while retaining the original powers of the amplitudes. -/
noncomputable section
namespace Cubic.Irregular
open Finset Rate

variable {S : Type*} [Fintype S] {A : Matrix S S ℝ} {w : S → ℝ}

noncomputable def signedModel (w : S → ℝ) (A : Matrix S S ℝ) (t : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j => w i * w j * (1 - t * A i j)

noncomputable def lawAt (w : S → ℝ) (d : ℕ) (i : S) := w i ^ d

theorem pendant_sum (hs : ∀ i j, A i j = A j i) (hw : Centred A w)
    (t : ℝ) (i : S) :
    (∑ u, signedModel w A t u i) = mass w * w i := by
  have he : (∑ u, signedModel w A t u i) =
      av w (fun u => w i - (w i * t) * A u i) := by
    exact sum_congr rfl fun u _ => by simp only [signedModel,Matrix.of_apply]; ring
  rw [he,av_sub,constant_mean,av_mul,centred_column hs hw,mul_zero,sub_zero]

private theorem edge_terms (f : Fin 6 × Fin 6 → ℝ) :
    (∏ e ∈ G, f e) = f (0,1) * f (1,2) * f (0,2) * f (3,1) * f (4,2) * f (5,2) := by
  simp [G,mul_assoc]

private theorem assignments_step {n : ℕ} (F : (Fin (n+1) → S) → ℝ) :
    (∑ x, F x) = ∑ i, ∑ xs : Fin n → S, F (Fin.cons i xs) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => S)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem eliminate_pendants (H : Matrix S S ℝ) :
    Z G H = ∑ i, ∑ j, ∑ k, H i j * H j k * H i k * (∑ p, H p j) * (∑ p, H p k) ^ 2 := by
  simp only [Z,part,prod_const_one,one_mul,edge_terms]
  simp only [assignments_step,Fintype.sum_unique,Fin.cons_zero,Fin.cons_succ,
    show (1 : Fin 6) = Fin.succ 0 from rfl,show (2 : Fin 6) = Fin.succ 1 from rfl,
    show (3 : Fin 6) = Fin.succ 2 from rfl,show (4 : Fin 6) = Fin.succ 3 from rfl,
    show (5 : Fin 6) = Fin.succ 4 from rfl]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  change (∑ p, ∑ q, ∑ r, H i j * H j k * H i k * H p j * H q k * H r k) = _
  simp only [← mul_sum,← sum_mul,pow_two]
  rw [mul_assoc _ (∑ p, H p k)]

/-- The triangle carries the second, third and fourth powers even though
none of the three pendant edges is in the triangle. -/
theorem original_degrees (hs : ∀ i j, A i j = A j i) (hw : Centred A w) (t : ℝ) :
    Z G (signedModel w A t) = mass w ^ 3 *
      triangleSum A (lawAt w 2) (lawAt w 3) (lawAt w 4) t := by
  rw [eliminate_pendants]
  simp only [pendant_sum hs hw,triangleSum,av,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [lawAt,signedModel,Matrix.of_apply]
  ring

/-- No contribution survives except the empty selection and the full triangle. -/
theorem signed_formula (hs : ∀ i j, A i j = A j i) (hw : Centred A w)
    (h₃ : Centred A (lawAt w 3)) (h₄ : Centred A (lawAt w 4)) (t : ℝ) :
    Z G (signedModel w A t) = mass w ^ 3 *
      (mass (lawAt w 2) * mass (lawAt w 3) * mass (lawAt w 4) -
        t ^ 3 * triangleTerm A (lawAt w 2) (lawAt w 3) (lawAt w 4)) := by
  rw [original_degrees hs hw,triangle_expansion hs h₃ h₄]

end Cubic.Irregular
