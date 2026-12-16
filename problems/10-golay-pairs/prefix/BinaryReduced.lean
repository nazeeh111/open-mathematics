import BinaryRows
namespace PrefixBound
open Polynomial Matrix Finset
open scoped Matrix
set_option maxHeartbeats 325000
set_option Elab.async false
noncomputable section
variable {n p d : ℕ} {A B : ℤ[X]}

def reduceTo (p : ℕ) (A : ℤ[X]) := A.map (Int.castRingHom (ZMod p))

lemma paired_cast (p n : ℕ) (A B : ℤ[X]) (i j : Fin n) :
    (paired n A B i j : ZMod p) = paired n (reduceTo p A) (reduceTo p B) i j := by
  simp only [paired,Matrix.add_apply,Matrix.mul_apply,transpose_apply,Int.cast_add,
    Int.cast_sum, Int.cast_mul,toe_apply,reduceTo,Polynomial.coeff_map,Int.coe_castRingHom,
    apply_ite Int.cast,Int.cast_zero]

theorem lower_rows [NeZero p] {W : (ZMod p)[X]} {a : ZMod p}
    (first : A.coeff 0=1) (w0 : W.coeff 0=1) (size : W.natDegree ≤ d)
    (ha : a*a= -1) (eq : reduceTo p B*W=C a*(reduceTo p A*reflect d W)) (n : ℕ) :
    ∃ U : Sq n, (∀ i j, i<j → U i j=0) ∧ (∀ i, U i i=1) ∧
      ∀ i j : Fin n, d ≤ i.val → (p:ℤ) ∣ (U * paired n A B * Uᵀ) i j := by
  have hA : (reduceTo p A).coeff 0=1 := by simp [reduceTo,first]
  obtain ⟨S,sc,hs⟩:=prefix_rows (K:=ZMod p) (A:=reduceTo p A)
    (B:=reduceTo p B) (W:=W) (a:=a) (d:=d) hA w0 size ha eq n
  let U : Sq n:= Matrix.of fun i j => if i=j then 1 else ((toe n S i j).val:ℤ)
  have cast (i j) : (U i j : ZMod p) = toe n S i j := by
    by_cases hij : i = j
    · subst j
      simp [U,sc]
    · simp only [U, of_apply, if_neg hij, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨U,?_,by intro i; simp [U],?_⟩
  · intro i j hij
    simp [U,ne_of_lt hij,not_le_of_gt hij]
  · intro i j hi
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hs i j hi]
    simp only [Matrix.mul_apply, transpose_apply, Int.cast_sum, Int.cast_mul, cast, paired_cast]
#print axioms paired_cast
#print axioms lower_rows
end
end PrefixBound
