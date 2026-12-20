import Bar
import FilterContinuation
import UnitaryReduction

/-!
For a rank-two support preserved by a skew conjugation, choose a phase
on its isometry.  Instrument success is unchanged by the three phases.
-/

namespace LOCC.QuquartTree
open Matrix
noncomputable section

theorem skew₂_unitary : skew₂ᴴ * skew₂ = 1 := by
  apply Matrix.ext
  intro i j
  rcases binary_cases i with rfl | rfl <;> rcases binary_cases j with rfl | rfl <;>
    simp [skew₂,Matrix.mul_apply,Fin.sum_univ_two]

private theorem diagonal_skew_zero {T : QubitGate} (skew : Tᵀ = -T) (i : Binary) :
    T i i = 0 := by
  have eq : T i i = -T i i := congrArg (fun X : QubitGate => X i i) skew
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul,mul_zero]
  exact eq_neg_iff_add_eq_zero.mp eq

theorem skew₂_multiple {T : QubitGate} (skew : Tᵀ = -T) (iso : Tᴴ*T=1) :
    ∃ a : ℂ, star a * a = 1 ∧ T = a • skew₂ := by
  let a := T 0 1
  have eq : T = a • skew₂ := by
    have off : T 1 0 = -T 0 1 := congrArg (fun X : QubitGate => X 0 1) skew
    apply Matrix.ext
    intro i j
    rcases binary_cases i with rfl | rfl <;> rcases binary_cases j with rfl | rfl <;>
      simp [a,skew₂,diagonal_skew_zero skew,off]
  rw [eq,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,skew₂_unitary,
    smul_smul] at iso
  have diag := congrArg (fun A : QubitGate => A 0 0) iso
  exact ⟨a,by simpa using diag,eq⟩

theorem phase_intertwines {Q : Gate} {X : Frame} (skew : Qᵀ = -Q)
    (unit : Qᴴ * Q = 1) (iso : Xᴴ * X = 1) (stable : respects Q (X * Xᴴ)) :
    ∃ c : ℂ, star c * c = 1 ∧ intertwines Q (c • X) := by
  let T := Xᴴ * Q * bar X
  have stab : Q * bar (X * Xᴴ) = X * Xᴴ * Q := stable
  have lift : X * T = Q * bar X := calc
    _ = X * Xᴴ * Q * bar X := by simp only [T,Matrix.mul_assoc]
    _ = Q * bar (X * Xᴴ) * bar X := by rw [stab]
    _ = Q * bar X := by
      rw [Matrix.mul_assoc,← bar_mul,Matrix.mul_assoc,iso,Matrix.mul_one]
  have sk : Tᵀ = -T := by
    unfold T
    rw [transpose_mul,transpose_mul,bar_transpose,skew,Matrix.neg_mul,Matrix.mul_neg,
      ← Matrix.mul_assoc]
    rfl
  have ut : Tᴴ * T = 1 := calc
    _ = (X*T)ᴴ * (X*T) := by
      rw [conjTranspose_mul X T,← Matrix.mul_assoc (Tᴴ*Xᴴ) X T,Matrix.mul_assoc Tᴴ Xᴴ X,
        iso,Matrix.mul_one]
    _ = (Q*bar X)ᴴ * (Q*bar X) := by rw [lift]
    _ = 1 := by
      rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Qᴴ Q,unit,Matrix.mul_one,
        bar_adjoint,← bar_mul,iso,bar_unit]
  obtain ⟨a,ha,ta⟩ := skew₂_multiple sk ut
  obtain ⟨c,hc,cu⟩ := unit_power_root a ha (show (2 : ℕ) ≠ 0 by decide)
  refine ⟨c,cu,?_⟩
  change Q * bar (c • X) = (c • X) * skew₂
  rw [bar_scale,Matrix.mul_smul,← lift,ta,Matrix.mul_smul,smul_smul,← hc,pow_two,
    ← mul_assoc,cu,one_mul,Matrix.smul_mul]

theorem phase_support {X : Frame} {c : ℂ} (hc : star c * c = 1) :
    (c • X) * (c • X)ᴴ = X * Xᴴ := by
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    mul_comm c (star c),hc,one_smul]

theorem phase_continuation {X : Label → Frame} {c : Label → ℂ}
    (ph : ∀ i, star (c i) * c i = 1)
    (cont : continuation (fun i => (c i) • X i)) : continuation X := by
  have nz (i : Label) : c i ≠ 0 := by
    intro z
    have eq := ph i
    rw [z,mul_zero] at eq
    exact zero_ne_one eq
  obtain ⟨B,v,hB,hv,success⟩ := cont
  refine ⟨B,v,hB,hv,?_⟩
  intro b l i j bad
  have eq := success b l i j bad
  rw [Matrix.mul_smul,Matrix.smul_mul,conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul] at eq
  exact (smul_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left
    (star_ne_zero.mpr (nz i)))).resolve_left (nz j)

end
#print axioms phase_intertwines
#print axioms phase_continuation
end LOCC.QuquartTree
