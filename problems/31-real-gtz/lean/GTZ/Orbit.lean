import GTZ.Result
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
Signed permutations and orthogonal changes of column basis. Two
isometries presenting the same graph differ by an orthogonal matrix.
The sum of cubes of the row leverage scores distinguishes the examples.
-/

noncomputable section
namespace GTZ
open Matrix

abbrev Order6 := Equiv.Perm (Fin 6)
abbrev Sign6 := Fin 6 → ℝ

def signedRows (U : Rows) (e : Order6) (s : Sign6) : Rows :=
  Matrix.of fun i j => s i * U (e i) j

def RowSigns (s : Sign6) : Prop := ∀ i, s i ^ 2 = 1

def Equivalent (U V : Rows) : Prop :=
  ∃ (e : Order6) (s : Sign6) (Q : Mat), RowSigns s ∧ Qᵀ * Q = 1 ∧
    signedRows U e s = V * Q

def leverage (U : Rows) (i : Fin 6) := (U * Uᵀ) i i
def moment (U : Rows) := ∑ i, (leverage U i)^3

theorem signed_isometry {U : Rows} (hU : Uᵀ * U = 1) (e : Order6)
    {s : Sign6} (hs : RowSigns s) :
    (signedRows U e s)ᵀ * signedRows U e s = 1 :=
  Matrix.ext fun i j => calc
    _ = ∑ x, U (e x) i * U (e x) j :=
      Finset.sum_congr rfl fun x _ =>
        show s x * U (e x) i * (s x * U (e x) j) = _ from
          calc
            _ = s x ^ 2 * (U (e x) i * U (e x) j) := by ring
            _ = _ := by rw [hs,one_mul]
    _ = (Uᵀ * U) i j := Equiv.sum_comp e (fun x => U x i * U x j)
    _ = _ := by rw [hU]

theorem signed_energy (U : Rows) (e : Order6) {s : Sign6} (hs : RowSigns s)
    (π : Split) (x : V) :
    energy (topRows (signedRows U e s) π *ᵥ x) =
      energy (topRows U (π.trans e) *ᵥ x) :=
  by
    unfold energy dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    have eq : (topRows (signedRows U e s) π *ᵥ x) i =
        s (π (.inl i)) * (topRows U (π.trans e) *ᵥ x) i := by
      simp only [topRows,submatrix_apply,signedRows,of_apply,mulVec,dotProduct,
        id_eq,Equiv.trans_apply,Finset.mul_sum,mul_assoc]
    rw [eq,← pow_two,mul_pow,hs,one_mul,pow_two]

theorem signed_strict {U : Rows} (h : Strict U) (e : Order6)
    {s : Sign6} (hs : RowSigns s) : Strict (signedRows U e s) :=
  h.elim fun π hπ =>
    ⟨π.trans e.symm,fun x hx => by
      have re : (π.trans e.symm).trans e = π := Equiv.ext fun i => e.apply_symm_apply _
      rw [signed_energy _ _ hs,re]
      exact hπ x hx⟩

theorem right_strict {U : Rows} {Q : Mat} (h : Strict (U * Q)) (hq : Qᵀ * Q = 1) :
    Strict U :=
  have hq' : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hq
  h.elim fun π hπ =>
    ⟨π,fun x hx =>
      have right : Q *ᵥ (Qᵀ *ᵥ x) = x := by rw [mulVec_mulVec,hq',one_mulVec]
      have hn : Qᵀ *ᵥ x ≠ 0 := fun h0 => hx (right.symm.trans (by rw [h0,mulVec_zero]))
      have same : energy (Qᵀ *ᵥ x) = energy x := by
        have step := dotProduct_mulVec x Q (Qᵀ *ᵥ x)
        simpa only [energy,right,← mulVec_transpose] using step.symm
      by simpa only [same,top_mul,← mulVec_mulVec,right] using hπ _ hn⟩

theorem Equivalent.strict {U V : Rows} (h : Equivalent U V) (hu : Strict U) : Strict V :=
  h.elim fun e he => he.elim fun _ hs => hs.elim fun Q hq =>
    right_strict (Q := Q) (hq.2.2 ▸ signed_strict hu e hq.1) hq.2.1

theorem signed_leverage (U : Rows) (e : Order6) {s : Sign6} (h : RowSigns s)
    (i : Fin 6) : leverage (signedRows U e s) i = leverage U (e i) :=
  by
    simp only [leverage,mul_apply,transpose_apply,signedRows,of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_two,mul_pow,h,one_mul,pow_two]

theorem Equivalent.moment_eq {U V : Rows} (h : Equivalent U V) : moment U = moment V :=
  h.elim fun e he => he.elim fun s hs => hs.elim fun Q hq =>
    have orth : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hq.2.1
    have eq : signedRows U e s * (signedRows U e s)ᵀ = V * Vᵀ := by
      rw [hq.2.2,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc V Q,orth,Matrix.mul_one]
    calc
      _ = ∑ i, (leverage U (e i))^3 := (Equiv.sum_comp e (fun i => leverage U i ^ 3)).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by
        rw [← signed_leverage U e hq.1 i,leverage,eq,leverage]

theorem right_factor_nonsingular (W : Rows) (A : Mat) (h : (W*A)ᵀ * (W*A) = 1) :
    A.det ≠ 0 :=
  fun e =>
    have hd := congrArg Matrix.det h
    by
      rw [transpose_mul,Matrix.mul_assoc,det_mul,det_transpose,e,zero_mul,det_one] at hd
      exact zero_ne_one hd

theorem orthogonal_change (U V W : Rows) (A B : Mat)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) (a : U = W * A) (b : V = W * B) :
    ∃ Q : Mat, Qᵀ * Q = 1 ∧ U = V * Q :=
  have hb := right_factor_nonsingular W B (b ▸ hv)
  let Q := (chart Bᵀ Aᵀ)ᵀ
  have eq : B * Q = A := by
    simpa only [transpose_mul,transpose_transpose] using
      congrArg Matrix.transpose (chart_mul Bᵀ Aᵀ (by rw [det_transpose]; exact hb))
  have he : U = V * Q := by rw [a,b,Matrix.mul_assoc,eq]
  ⟨Q,by
    rw [he,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᵀ V,hv,Matrix.one_mul] at hu
    exact hu,he⟩

end GTZ
