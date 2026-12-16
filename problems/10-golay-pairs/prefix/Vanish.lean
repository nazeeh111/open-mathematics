import GramCone

/-! Over any commutative ring, elementary triangular operations remove all but
the first d rows of a doubled prefix Gram matrix. -/
namespace PrefixBound
open Polynomial Finset
open scoped Matrix
set_option maxHeartbeats 1600000
set_option Elab.async false
noncomputable section
variable {R : Type*} [CommRing R]
variable {K : Type*} [CommRing K] {n d : ℕ}

def paired (n : ℕ) (A B : R[X]) :=
  toe n A * (toe n A)ᵀ + toe n B * (toe n B)ᵀ

lemma sandwich (S A B : R[X]) :
    toe n S * paired n A B * (toe n S)ᵀ = paired n (S*A) (S*B) := by
  simp only [paired,toe_mul,Matrix.transpose_mul,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

lemma toe_equal {X1 X2 : R[X]} (h : X^n ∣ X1-X2) :
    toe n X1 = toe n X2 := by
  ext i j
  rw [toe_apply,toe_apply]
  split_ifs
  · have u := X_pow_dvd_iff.mp h (i.val-j.val) (by omega)
    rw [coeff_sub,sub_eq_zero] at u
    exact u
  · rfl

lemma scaled {a : K} (ha : a*a = -1) (W : K[X]) (i j : Fin n) :
    (toe n (C a*W)*(toe n (C a*W))ᵀ) i j =
      - (toe n W * (toe n W)ᵀ) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  simp only [Matrix.transpose_apply,toe_apply,coeff_C_mul]
  split_ifs <;> try simp only [zero_mul,mul_zero,neg_zero]
  rw [mul_mul_mul_comm,ha,neg_one_mul]

theorem prefix_rows {A B W : K[X]} {a : K}
    (first : A.coeff 0 = 1) (w0 : W.coeff 0 = 1) (size : W.natDegree≤d)
    (ha : a*a= -1) (eq : B*W=C a*(A*reflect d W)) (n : ℕ) :
    ∃ S : K[X], S.coeff 0=1 ∧ ∀ i j : Fin n, d≤i.val →
       (toe n S * paired n A B * (toe n S)ᵀ) i j=0 := by
  have h : IsCoprime X A := by
    obtain ⟨f,hf⟩:=X_dvd_iff.mpr (show (1-A).coeff 0=0 by simp [first])
    exact ⟨f,1,by rw [mul_comm f,←hf];ring⟩
  obtain ⟨u,v,hv⟩ : IsCoprime (X^(n+1)) A := h.pow_left
  let S := v*W
  have v1 : X^(n+1) ∣ v*A-1 := by
    refine ⟨-u,?_⟩
    calc
      _ = v*A-(u*X^(n+1)+v*A) := by rw [hv]
      _ = _ := by ring
  have v2 : X^n ∣ v*A-1 := dvd_trans (pow_dvd_pow X (Nat.le_succ n)) v1
  have z := X_pow_dvd_iff.mp v1 0 (by omega)
  rw [coeff_sub, mul_coeff_zero, first, mul_one, coeff_one_zero, sub_eq_zero] at z
  refine ⟨S,by rw [show S=v*W by rfl,mul_coeff_zero,z,w0,one_mul],?_⟩
  have l : toe n (S*A)=toe n W := by
    apply toe_equal
    rw [show S*A-W=(v*A-1)*W by unfold S;ring]
    exact dvd_mul_of_dvd_left v2 W
  have r : toe n (S*B)=toe n (C a*reflect d W) := by
    apply toe_equal
    have e : S*B=v*(B*W) := by unfold S;ring
    rw [e,eq,show v*(C a*(A*reflect d W))-C a*reflect d W=
        (v*A-1)*(C a*reflect d W) by ring]
    exact dvd_mul_of_dvd_left v2 _
  intro i j hi
  rw [sandwich,paired,l,r,Matrix.add_apply,scaled ha,
    toe_reflect size i j hi,add_neg_cancel]

#print axioms prefix_rows
end
end PrefixBound
