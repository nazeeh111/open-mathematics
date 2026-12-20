import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-! The rank-one change of the SII MathRSI team. This equivalence has
no geometric hypotheses. It is a transfer at a fixed field and order. -/
namespace AJT.Fibres
open Matrix
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

private def move (u : ι → K) (j : ι) (c : K) : Matrix ι ι K :=
  1 + Matrix.of fun i l => if j = l then c * u i else 0

private theorem action (u : ι → K) (j : ι) (c : K) (x : ι → K) :
    (move u j c).mulVec x = x + (c*x j) • u := by
  rw [move, Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct, smul_eq_mul, ite_mul, mul_right_comm]

private theorem pair (u : ι → K) (j : ι) (c d : K)
    (h : d + c + c*d*u j = 0) : move u j c * move u j d = 1 := by
  have go (x : ι → K) :
      (move u j c * move u j d).mulVec x = (1 : Matrix ι ι K).mulVec x := by
    rw [← Matrix.mulVec_mulVec, action, action, Matrix.one_mulVec]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = x i + (d + c + c*d*u j) * (x j*u i) := by ring
      _ = x i := by rw [h,zero_mul,add_zero]
  ext i k
  simpa only [Matrix.mulVec_single_one] using congrFun (go (Pi.single k 1)) i

private theorem unitMove (u : ι → K) (j : ι) (c : K) (h : 1 + c*u j ≠ 0) :
    IsUnit (move u j c) := by
  let d := (-c) / (1 + c*u j)
  have hd : d * (1 + c*u j) = -c := div_mul_cancel₀ _ h
  have eq : d + c + c*d*u j = 0 := by
    calc
      _ = d * (1 + c*u j) + c := by ring
      _ = 0 := by rw [hd,neg_add_cancel]
  refine ⟨⟨move u j c,move u j d,pair u j c d eq,pair u j d c ?_⟩,rfl⟩
  rw [add_comm c d,mul_comm d c,eq]

private theorem scalar [Fintype K] (size : 3 ≤ Fintype.card K) (v : K) :
    ∃ c : K, c ≠ 0 ∧ 1 + c*v ≠ 0 := by
  classical
  by_cases hv : v = 0
  · exact ⟨1,one_ne_zero,by simp [hv]⟩
  by_contra bad
  have hu (x : K) (hx : x ≠ 0) : 1 + x*v = 0 := by
    by_contra q
    exact bad ⟨x,hx,q⟩
  have inj : Function.Injective (fun x : K => decide (x = 0)) := by
    intro x y h
    by_cases hx : x = 0
    · have hy : y = 0 := by simpa [hx] using h.symm
      exact hx.trans hy.symm
    have hy : y ≠ 0 := by simpa [hx] using h.symm
    exact mul_right_cancel₀ hv (add_left_cancel ((hu x hx).trans (hu y hy).symm))
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_bool] at le
  omega

theorem matrixIff [Fintype K] (size : 3 ≤ Fintype.card K) :
    (∀ A : Matrix ι ι K, IsUnit A →
      ∃ x : ι → K, (∀ i, x i ≠ 0) ∧ (∀ i, (∑ j, A i j * x j) ≠ 0)) ↔
    (∀ A : Matrix ι ι K, IsUnit A → ∀ a b : ι → K,
      ∃ x : ι → K, (∀ i, x i ≠ a i) ∧ (∀ i, (∑ j, A i j * x j) ≠ b i)) := by
  constructor
  · intro holds A inv a b
    cases isEmpty_or_nonempty ι with
    | inl empty => exact ⟨0,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
    | inr nonempty =>
      obtain ⟨j⟩ := nonempty
      obtain ⟨B,rfl⟩ := inv
      let M := B.val
      let u := a - B.inv.mulVec b
      have hu : M.mulVec u = M.mulVec a - b := by
        change B.val.mulVec (a - B.inv.mulVec b) = B.val.mulVec a - b
        rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,B.val_inv,Matrix.one_mulVec]
      obtain ⟨c,hc,ok⟩ := scalar size (u j)
      obtain ⟨z,hz,hw⟩ := holds (M * move u j c) (B.isUnit.mul (unitMove u j c ok))
      let t := c*z j
      have ht : t ≠ 0 := mul_ne_zero hc (hz j)
      refine ⟨a + t⁻¹ • z,?_,?_⟩
      · intro i h
        have q : t⁻¹ * z i = 0 := add_left_cancel (show a i + t⁻¹ * z i = a i + 0 by
          rw [add_zero]; exact h)
        exact mul_ne_zero (inv_ne_zero ht) (hz i) q
      · intro i h
        change M.mulVec (a + t⁻¹ • z) i = b i at h
        apply hw i
        change (M * move u j c).mulVec z i = 0
        rw [← Matrix.mulVec_mulVec,action,Matrix.mulVec_add,Matrix.mulVec_smul,hu]
        rw [Matrix.mulVec_add,Matrix.mulVec_smul] at h
        simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
        change M.mulVec z i + t * (M.mulVec a i - b i) = 0
        rw [← h]
        simp only [sub_add_cancel_left, mul_neg, ← mul_assoc, mul_inv_cancel₀ ht, one_mul,
          add_neg_cancel]
  · intro h A inv
    exact h A inv 0 0

#print axioms matrixIff
end AJT.Fibres
