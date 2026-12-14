import Prophet58.MeshLedger
import Prophet58.OneComplete

/-! Identification of the scalar boundary parameter with the exact ratio. -/

namespace Prophet58.Mesh
noncomputable section
open Threshold

variable {n m i : ℕ} {a b : ℝ}

theorem value_of_cuts (C : Cuts m a) (A : Maximizer 0 m) : supply 0 m A.f = 1+a := by
  apply le_antisymm
  · have e := C.read (T := matrix A.f) A.cont (fun i hi p hp _ _ =>
      supports A.cont 0 (m+1) 0 le_rfl i hi p hp)
    rwa [A.root,mul_one] at e
  · have v := A.certificate _ _ (roof_fixed _ _ C.trial) (roof_under _ _ C.trial)
    exact le_of_mul_le_mul_right (C.objective.trans v) (C.sum_pos _)

theorem Boundary.identity (B : Boundary n a) : val 1 n = (1+a)⁻¹ := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by have := B.hn;omega⟩
  obtain ⟨C⟩ := knots B
  obtain ⟨A⟩ := maximizer 0 m
  rw [show m+2=0+m+2 by omega,A.sharp,value_of_cuts C A]

theorem Boundary.strict (A : Boundary n a) (B : Boundary (n+1) b) : a < b := by
  have h := A.hn
  obtain ⟨m,e⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  have u : val 1 (n+1) < val 1 n := by
    rw [e]
    exact One.drop m
  rw [A.identity,B.identity] at u
  have ha := A.positive
  have hb := B.positive
  exact lt_of_add_lt_add_left ((inv_lt_inv₀ (by positivity : 0 < 1+b)
    (by positivity : 0 < 1+a)).mp u)

theorem Boundary.mono (A : Boundary i a) (B : Boundary n b) (h : i ≤ n) : a ≤ b := by
  induction n, h using Nat.le_induction generalizing b with
  | base =>
    have p := A.positive
    have q := B.positive
    have v := A.identity.symm.trans B.identity
    rw [inv_inj] at v
    exact le_of_eq (add_left_cancel v)
  | succ j hj ih =>
    obtain ⟨c,C⟩ := exists_boundary (A.hn.trans hj)
    exact (ih C).trans (C.strict B).le

theorem Boundary.two (A : Boundary 2 a) : 1/6 < a := by
  obtain ⟨C⟩ := knots A
  have y := C.next 1 le_rfl
  have x := C.next 0 (by omega)
  rw [C.left] at x
  rw [C.right] at y
  norm_num at x y
  by_contra! h
  have t : 5/12 ≤ C.y 1 := by linarith only [y,h]
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/12) t 2
  linarith only [p,x,h]

theorem Boundary.lower (A : Boundary n a) : 1/6 < a := by
  obtain ⟨b,B⟩ := exists_boundary (show 2 ≤ 2 by decide)
  exact B.two.trans_le (B.mono A A.hn)

end
end Prophet58.Mesh
