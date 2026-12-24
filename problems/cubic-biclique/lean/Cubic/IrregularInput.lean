import Cubic.IrregularLeaves
import Cubic.IrregularTrace

/-!
The three laws in the six-spin example of Kripner et al. The signed
coordinates are Xᵢ = ±bᵣ/aᵣ. The weights below keep normalizers separate.
-/
noncomputable section
namespace Cubic.Irregular
open Finset Matrix Rate

noncomputable def weights : Fin 6 → ℝ := ![1,1,256,256,65536,65536]

noncomputable def vectors : Fin 6 → Fin 2 → ℝ :=
  ![![1,0], ![-1,0], ![1/1024,1/1024], ![-1/1024,-1/1024],
    ![-1/16777216,2/16777216], ![1/16777216,-2/16777216]]

theorem weights_pos (i : Fin 6) : 0 < weights i := by
  fin_cases i <;> norm_num [weights]

theorem dots_expanded (i j : Fin 6) :
    dots vectors i j = vectors i 0 * vectors j 0 + vectors i 1 * vectors j 1 := by
  simp [dots,Fin.sum_univ_succ]

private theorem signed_coordinates (i : Fin 6) :
    (a i : ℝ) = weights i ∧
    (b i : ℝ) = 256 * weights i * vectors i 0 ∧
    (c i : ℝ) = 256 * weights i * vectors i 1 := by
  fin_cases i <;> norm_num [a,b,c,weights,vectors]

theorem scaled_input : M = (2 : ℝ) ^ 17 • signedModel weights (dots vectors) (1/2) := by
  ext i j
  rw [interaction,(signed_coordinates i).1,(signed_coordinates j).1,
    (signed_coordinates i).2.1,(signed_coordinates i).2.2,
    (signed_coordinates j).2.1,(signed_coordinates j).2.2]
  simp only [Matrix.smul_apply,smul_eq_mul,signedModel,of_apply,dots_expanded]
  ring

private theorem vector_mean (d : ℕ) (r : Fin 2) :
    av (lawAt weights d) (fun i => vectors i r) = 0 := by
  fin_cases r <;> simp [av,lawAt,weights,vectors,Fin.sum_univ_succ] <;> ring

theorem centred_at (d : ℕ) : Centred (dots vectors) (lawAt weights d) := by
  intro i
  change av (lawAt weights d) (fun j => dots vectors i j) = 0
  simp only [dots_expanded,av_add,av_mul,vector_mean,mul_zero,add_zero]

theorem weights_centred : Centred (dots vectors) weights := by
  have he : lawAt weights 1 = weights := funext fun _ => pow_one _
  exact he ▸ centred_at 1

/-- The second moments below include their factors s_d. -/
noncomputable def momentAt (d : ℕ) := secondMoment vectors (lawAt weights d)

private theorem moment_two :
    momentAt 2 = !![(139266 : ℝ)/65536,8188/65536;8188/65536,8200/65536] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [momentAt,secondMoment,lawAt,vectors,weights,Fin.sum_univ_succ]

private theorem moment_three :
    momentAt 3 = !![(2359296 : ℝ)/65536,1835008/65536;1835008/65536,2621440/65536] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [momentAt,secondMoment,lawAt,vectors,weights,Fin.sum_univ_succ]

private theorem moment_four :
    momentAt 4 = !![(9126936576 : ℝ)/65536,-16642998272/65536;
      -16642998272/65536,34896609280/65536] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [momentAt,secondMoment,lawAt,vectors,weights,Fin.sum_univ_succ]

theorem mixed_value :
    trace (momentAt 2 * momentAt 3 * momentAt 4) = -(8 * 22466248714 / 65536 : ℝ) := by
  rw [moment_two,moment_three,moment_four]
  norm_num [trace,diag_apply,mul_apply,Fin.sum_univ_succ]

theorem common_degree (d : ℕ) : 0 ≤ trace (momentAt d ^ 3) := by
  have h (i : Fin 6) : 0 ≤ lawAt weights d i := pow_nonneg (weights_pos i).le _
  rw [pow_succ,pow_two]
  exact trace_nonnegative vectors h h h (Or.inl rfl)

theorem exact_expansion (t : ℝ) :
    Z G (signedModel weights (dots vectors) t) =
      mass weights ^ 3 * (mass (lawAt weights 2) * mass (lawAt weights 3) *
        mass (lawAt weights 4) + t ^ 3 * (8 * 22466248714 / 65536)) := by
  rw [signed_formula (dots_sym _) weights_centred (centred_at 3) (centred_at 4),mixed_trace]
  rw [show secondMoment vectors (lawAt weights 2) = momentAt 2 from rfl,
    show secondMoment vectors (lawAt weights 3) = momentAt 3 from rfl,
    show secondMoment vectors (lawAt weights 4) = momentAt 4 from rfl,mixed_value,mul_neg,sub_neg_eq_add]

end Cubic.Irregular
