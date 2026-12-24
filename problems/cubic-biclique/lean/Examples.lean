import Cubic.Rate
import Cubic.IrregularProduct
import Cubic.IrregularMechanism
import Cubic.IrregularRank
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Checks on concrete graphs and interactions. All finite decisions use
kernel reduction. The identity interaction is a negative control. -/
noncomputable section
namespace Cubic.Examples
open Cubic.Edges Cubic.Stability Finset Matrix
open scoped Matrix

noncomputable def tetrahedron : Edges (Fin 4) :=
  {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)}

theorem tetrahedron_valid : tetrahedron.Simple ∧ tetrahedron.CubicGraph := by
  unfold Simple CubicGraph
  decide

private noncomputable def I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Only the two constant assignments survive on either connected graph. -/
private theorem connected_value {V : Type*} [Fintype V] [DecidableEq V]
    (E : Edges V) (v : V)
    (hc : ∀ f : V → Fin 2, (∀ e ∈ E, f e.1 = f e.2) → ∀ i, f i = f v) :
    Z E I₂ = 2 := by
  let k (i : Fin 2) (_ : V) := i
  have hi : Function.Injective k := fun _ _ h => congrFun h v
  simp only [Z,part,prod_const_one,one_mul]
  rw [← sum_subset (subset_univ (univ.image k)) ?_, sum_image hi.injOn]
  · simp [k,I₂]
  · intro f _ hn
    have h : ∃ e ∈ E, f e.1 ≠ f e.2 := by
      by_contra! he
      exact hn (mem_image.mpr ⟨f v,mem_univ _,funext fun i => (hc f he i).symm⟩)
    obtain ⟨e,he,hne⟩ := h
    exact prod_eq_zero he (by simp [I₂,Matrix.one_apply,hne])

private theorem tetrahedron_value : Z tetrahedron I₂ = 2 := by
  apply connected_value tetrahedron 0
  intro f h i
  fin_cases i
  · rfl
  · exact (h (0,1) (by decide)).symm
  · exact (h (0,2) (by decide)).symm
  · exact (h (0,3) (by decide)).symm

private theorem benchmark_value : Z K33 I₂ = 2 := by
  apply connected_value K33 (.inl 0)
  intro f h
  have e (i j : Fin 3) : f (.inl i) = f (.inr j) :=
    h (.inl i,.inr j) (by simp [K33,bip])
  rintro (i|j)
  · exact (e i 0).trans (e 0 0).symm
  · exact (e 0 j).symm

/-- The two-positive-eigenvalue identity matrix reverses the inequality. -/
theorem wrong_inertia : Z tetrahedron I₂ ^ 6 > Z K33 I₂ ^ Fintype.card (Fin 4) := by
  rw [tetrahedron_value,benchmark_value,Fintype.card_fin]
  norm_num

private theorem bipartite {V : Type*} {E : Edges V} (f : V → Bool)
    (h : ∀ x y, E.Adj x y → f x ≠ f y) (x : V) : ¬ E.Tri x := by
  rintro ⟨y,z,hxy,hxz,hyz⟩
  have h₁ := h x y hxy
  have h₂ := h x z hxz
  have h₃ := h y z hyz
  cases hx : f x <;> cases hy : f y <;> cases hz : f z <;>
    simp [hx, hy, hz] at h₁ h₂ h₃

noncomputable def diamond : Edges (Fin 4) := {(0,1),(1,2),(2,0),(0,3),(3,1)}
noncomputable def prism : Edges (Fin 6) := {(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)}

theorem diamond_clear : diamond.Tri 0 ∧ diamond.Clear 0 := by
  refine ⟨⟨1,2,by decide,by decide,by decide⟩,fun v _ => ?_⟩
  exact bipartite (fun u : Fin 4 => decide (u = 1)) (by decide) v

theorem four_complete : tetrahedron.Four univ := by
  unfold Four
  decide

theorem prism_all (u : Fin 6) : prism.Tri u := by
  let a : Fin 6 → Fin 6 := ![1,2,0,4,5,3]
  let b : Fin 6 → Fin 6 := ![2,0,1,5,3,4]
  have hall : ∀ v, prism.Adj v (a v) ∧ prism.Adj v (b v) ∧ prism.Adj (a v) (b v) := by
    unfold a b
    decide
  exact ⟨a u, b u, hall u⟩

theorem prism_pair : prism.Pair 0 3 where
  join := by decide
  left := prism_all _
  right := prism_all _
  separate := by decide
  left_complete := by decide
  right_complete := by decide
  closed := fun _ v _ _ => prism_all v
  clears := fun u _ => bipartite (fun x : Fin 6 => decide (x = 1 ∨ x = 5)) (by decide) u

noncomputable def cube : Edges (Fin 8) :=
  {(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4),(1,5),(2,6),(3,7)}

theorem outside_at_zero : ¬ InK33 cube 0 := by
  rintro ⟨A,B,h0,_,_,_,ha,hb⟩
  have h1 : (1 : Fin 8) ∈ B := by rw [← ha 0 h0]; decide
  have h2 : (2 : Fin 8) ∈ A := by rw [← hb 1 h1]; decide
  have bad : (6 : Fin 8) ∈ cube.nbr 0 := by rw [ha 0 h0,← ha 2 h2]; decide
  exact (show (6 : Fin 8) ∉ cube.nbr 0 by decide) bad

theorem no_triangle : cube.triangles.card = 0 := by
  let c := fun i : Fin 8 => decide (i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 7)
  have diff : ∀ i j, cube.Adj i j → c i ≠ c j := by unfold c; decide
  rw [card_eq_zero,eq_empty_iff_forall_not_mem]
  intro T hT
  obtain ⟨hc,ha⟩ := mem_triangles.mp hT
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp hc
  have h₁ := diff i j (ha i (by simp) j (by simp) ij)
  have h₂ := diff i k (ha i (by simp) k (by simp) ik)
  have h₃ := diff j k (ha j (by simp) k (by simp) jk)
  cases hi : c i <;> cases hj : c j <;> cases hk : c k <;>
    simp [hi,hj,hk] at h₁ h₂ h₃

theorem cube_plan {S : Type*} (W : Matrix S S ℝ) (μ : S → ℝ) :
    ∃ n : ℕ, 0 < n ∧ Plan W μ cube (fun _ => μ) n := by
  have hs : cube.Simple := by unfold Simple; decide
  have hc : cube.CubicGraph := by unfold CubicGraph; decide
  classical
  have ho : 0 < outsideCount cube :=
    card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,outside_at_zero⟩⟩
  obtain ⟨n,h,hn⟩ := packing hs hc W μ
  rw [no_triangle] at hn
  exact ⟨n,by omega,h⟩

private noncomputable def H : Matrix (Fin 3) (Fin 3) ℝ := !![0,2,0; 2,0,0; 0,0,0]
private noncomputable def U : Matrix (Fin 3) (Fin 3) ℝ := !![1,1,0; 1,-1,0; 0,0,1]
private noncomputable def d : Fin 3 → ℝ := ![1,-1,0]

/-- The two-spin antiferromagnetic matrix with a third spin whose row is zero. -/
theorem two_spin_zero_row :
    ∃ (a : Fin 3 → ℝ) (c : ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ),
      0 < c ∧ (∀ i, 0 ≤ a i) ∧ Cubic.Normal W (fun i => a i ^ 3) ∧
      ∀ i j, H i j = c * a i * a j * W i j := by
  have hs : Hᵀ = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hn (i j : Fin 3) : 0 ≤ H i j := by
    fin_cases i <;> fin_cases j <;> norm_num [H]
  have h : ∃ i j, 0 < H i j := ⟨0, 1, by norm_num [H]⟩
  have he : H = U * diagonal d * Uᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, U, d, Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply, Matrix.vecMul_diagonal]
  have hk (i : Fin 3) (hi : i ≠ 0) : d i ≤ 0 := by
    fin_cases i <;> norm_num [d] at hi ⊢
  exact Cubic.Normalization.of_diagonalization hs hn h he hk

theorem zero_row_on_cube : Z cube H ^ 6 ≤ Z K33 H ^ 8 := by
  obtain ⟨_,_,_,hc,_,hm,hf⟩ := two_spin_zero_row
  have hs : cube.Simple := by unfold Simple; decide
  have h3 : cube.CubicGraph := by unfold CubicGraph; decide
  simpa only [Fintype.card_fin] using transport_plain hs h3 hc hf hm

theorem rank_one_on_prism : Z prism (Matrix.of fun i j : Fin 2 => ((i : ℝ)+1)*((j : ℝ)+1)) ^ 6 =
    Z K33 (Matrix.of fun i j : Fin 2 => ((i : ℝ)+1)*((j : ℝ)+1)) ^ 6 := by
  have hs : prism.Simple := by unfold Simple; decide
  have h3 : prism.CubicGraph := by unfold CubicGraph; decide
  simpa only [Fintype.card_fin] using factor_eq
    (H := Matrix.of fun i j : Fin 2 => ((i : ℝ)+1)*((j : ℝ)+1)) (c := 1)
    (a := fun i : Fin 2 => (i : ℝ)+1) hs h3 (by intro i j; simp)

end Cubic.Examples
