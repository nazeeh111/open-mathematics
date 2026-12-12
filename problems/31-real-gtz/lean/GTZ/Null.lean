import GTZ.Spectral

/-!
A direct three-dimensional proof of the kernel criterion for real
matrices, using the same imports as the determinant calculation.
-/
noncomputable section
namespace GTZ
open Matrix

private def perp (v w : V) : V :=
  ![v 1*w 2 - v 2*w 1, v 2*w 0 - v 0*w 2, v 0*w 1 - v 1*w 0]

private theorem zero_row (A : Mat) (h : ∀ x : V, A *ᵥ x = 0 → x = 0)
    (r : V) (hp : ∀ j, perp r (A j) = 0) : r = 0 :=
  have he := h ![-r 1, r 0, 0] (funext fun i => by
    have b := congrFun (hp i) 2
    simp [perp] at b
    simp [mulVec,dotProduct,Fin.sum_univ_three]
    linarith only [b])
  have hf := h ![r 2, 0, -r 0] (funext fun i => by
    have b := congrFun (hp i) 1
    simp [perp] at b
    simp [mulVec,dotProduct,Fin.sum_univ_three]
    linarith only [b])
  funext fun i => by
    fin_cases i
    · exact congrFun he 1
    · simpa using congrFun he 0
    · exact congrFun hf 0

set_option maxHeartbeats 3500000 in
theorem singular_witness (A : Mat) (hd : A.det = 0) : ∃ v : V, v ≠ 0 ∧ A *ᵥ v = 0 :=
  Classical.byContradiction fun bad =>
    have h : ∀ x : V, A *ᵥ x = 0 → x = 0 :=
      fun x hx => Classical.byContradiction fun hn => bad ⟨x,hn,hx⟩
    have hp : ∀ i j, perp (A i) (A j) = 0 :=
      fun i j => h _ (funext fun k => by
        rw [det_fin_three] at hd
        fin_cases i <;> fin_cases j <;> fin_cases k
        all_goals simp [mulVec,dotProduct,Fin.sum_univ_three,perp]
        all_goals linarith only [hd])
    have zero : A = 0 := Matrix.ext fun i j => congrFun (zero_row A h _ (hp i)) j
    have absurd := congrFun (h ![1,0,0] (by rw [zero, zero_mulVec])) 0
    (one_ne_zero : (1:ℝ) ≠ 0) absurd

end GTZ
