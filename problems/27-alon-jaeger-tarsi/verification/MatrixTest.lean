import BinaryGrid

noncomputable section
namespace AJT.WangYang
open MvPolynomial Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

attribute [local instance] primeFive

/-- Three independently selectable copies of each column. -/
def triple (B : I → J → F) (i : I) (j : J × Fin 3) : F := B i j.1

private lemma cube (a b c : F)
    (h : (a=0 ∨ a=1) ∧ (b=0 ∨ b=1) ∧ (c=0 ∨ c=1)) :
    1 + (a+b+c) ≠ 0 := by
  exact (show ∀ x y z : F, (x=0 ∨ x=1) ∧ (y=0 ∨ y=1) ∧ (z=0 ∨ z=1) →
    1 + (x+y+z) ≠ 0 by decide) a b c h

/-- Check the certificate directly on columns. The conclusion is valid for
every target, with repeated columns and over an empty index type too. -/
theorem lists (B : I → J → F) (s : Finset (J × Fin 3))
    (len : s.card = Fintype.card I * 4)
    (nz : coeff (fours I) (∏ j ∈ s, lin (fun i => triple B i j)) ≠ 0)
    (t : I → F) :
    ∃ v : J → F, (∀ j, v j ≠ 0) ∧ ∀ i, ∑ j, B i j * v j = t i := by
  obtain ⟨z,hz,_,he⟩ := binary (triple B) s len nz (fun i => t i - ∑ j, B i j)
  refine ⟨fun j => 1 + ∑ a : Fin 3, z (j,a), fun j => ?_, fun i => ?_⟩
  · change 1 + (∑ a : Fin 3, z (j,a)) ≠ 0
    rw [Fin.sum_univ_three]
    exact cube _ _ _ ⟨hz _, hz _, hz _⟩
  · specialize he i
    rw [Fintype.sum_prod_type] at he
    simp only [triple] at he
    simp only [mul_add, mul_one, sum_add_distrib, Finset.mul_sum]
    rw [he, add_comm, sub_add_cancel]

/-- The columns of the augmented matrix [-A | I]. -/
def augmented (A : Matrix I I F) (i : I) : (I ⊕ I) → F :=
  Sum.elim (fun j => -A i j) (fun j => if j = i then 1 else 0)

/-- The concrete coefficient tested, with the identity columns included. -/
def score (A : Matrix I I F) (s : Finset ((I ⊕ I) × Fin 3)) : F :=
  coeff (fours I) (∏ j ∈ s, lin (fun i => triple (augmented A) i j))

/-- Every successful selection from the three copies certifies affine
avoidance at all input and output offsets. The certificate is explicit. -/
theorem affine (A : Matrix I I F) (s : Finset ((I ⊕ I) × Fin 3))
    (len : s.card = Fintype.card I * 4) (nz : score A s ≠ 0)
    (a b : I → F) :
    ∃ x : I → F, (∀ i, x i ≠ a i) ∧ (∀ i, A.mulVec x i ≠ b i) := by
  obtain ⟨v,hv,eq⟩ := lists (augmented A) s len nz (fun i => A.mulVec a i - b i)
  let u : I → F := fun i => v (.inl i)
  refine ⟨a+u, fun i h => hv (.inl i) ?_, fun i h => hv (.inr i) ?_⟩
  · exact add_left_cancel (show a i + v (.inl i) = a i + 0 by simpa using h)
  · specialize eq i
    rw [Fintype.sum_sum_type] at eq
    simp only [augmented, Sum.elim_inl, Sum.elim_inr, neg_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', mem_univ, if_true] at eq
    change -A.mulVec u i + v (.inr i) = A.mulVec a i - b i at eq
    rw [Matrix.mulVec_add, Pi.add_apply] at h
    rw [← h] at eq
    exact (add_left_cancel
      (show -(A.mulVec u i) + v (.inr i) = -(A.mulVec u i) + 0 by
        rw [eq]; ring))

theorem homogeneous (A : Matrix I I F) (s : Finset ((I ⊕ I) × Fin 3))
    (len : s.card = Fintype.card I * 4) (nz : score A s ≠ 0) :
    ∃ x : I → F, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0) :=
  affine A s len nz 0 0

#print axioms lists
#print axioms affine
#print axioms homogeneous
end AJT.WangYang
end
