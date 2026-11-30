import Clifford

namespace LOCC.HollowExtension

/-- A qutrit block whose last two off-diagonal entries have been matched. -/
structure MatchedBlock (A : Type) where
  a : A
  b : A
  c : A
  d : A
  e : A
  f : A
  g : A
  h : A

def entry (m : MatchedBlock A) (i j : Fin 3) : A :=
  if i = 0 then
    if j = 0 then m.a else if j = 1 then m.b else m.c
  else if i = 1 then
    if j = 0 then m.d else if j = 1 then m.e else m.f
  else
    if j = 0 then m.g else if j = 1 then m.f else m.h

def cofactor23 [Sub A] [Mul A] (m : MatchedBlock A) : A :=
  entry m 0 1 * entry m 2 0 - entry m 0 0 * entry m 2 1

def cofactor32 [Sub A] [Mul A] (m : MatchedBlock A) : A :=
  entry m 0 2 * entry m 1 0 - entry m 0 0 * entry m 1 2

theorem cross_product_of_equal_cofactors [Sub A] [Mul A]
    (cancel_sub_right : ∀ x y z : A, x - z = y - z → x = y)
    (m : MatchedBlock A) (cofactors_equal : cofactor23 m = cofactor32 m) :
    m.b * m.g = m.c * m.d := by
  have h : m.b * m.g - m.a * m.f = m.c * m.d - m.a * m.f := cofactors_equal
  exact cancel_sub_right _ _ _ h

/-- Entry matrix after conjugation by diag(phase,1,1), where inverse is the
    inverse phase. The diagonal entries are unchanged. -/
def phaseBlock [Mul A] (m : MatchedBlock A) (phase inverse : A) : MatchedBlock A :=
  ⟨m.a, inverse * m.b, inverse * m.c, m.d * phase,
    m.e, m.f, m.g * phase, m.h⟩

/-- The matched qutrit block is symmetric after the first-coordinate phase
    change whenever the two first-row/column matches hold. -/
theorem phaseBlock_symmetric [Mul A] (m : MatchedBlock A) (phase inverse : A)
    (match_b : inverse * m.b = m.d * phase)
    (match_c : inverse * m.c = m.g * phase) :
    ∀ i j : Fin 3, entry (phaseBlock m phase inverse) i j =
      entry (phaseBlock m phase inverse) j i := by
  intro i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
    subst i <;> subst j <;> simp [entry, phaseBlock, match_b, match_c]

/-- If the first matched pair is nonzero, its phase match forces the other
    one by the cofactor identity and multiplicative cancellation. -/
theorem symmetric_of_equal_cofactors_pivot12 [Sub A] [Mul A]
    (cancel_sub_right : ∀ x y z : A, x - z = y - z → x = y)
    (mul_assoc : ∀ x y z : A, (x * y) * z = x * (y * z))
    (mul_comm : ∀ x y : A, x * y = y * x)
    (m : MatchedBlock A) (phase inverse : A)
    (cancel_d : ∀ x y : A, x * m.d = y * m.d → x = y)
    (cofactors_equal : cofactor23 m = cofactor32 m)
    (match_b : inverse * m.b = m.d * phase) :
    ∀ i j : Fin 3, entry (phaseBlock m phase inverse) i j =
      entry (phaseBlock m phase inverse) j i := by
  have cross := cross_product_of_equal_cofactors cancel_sub_right m cofactors_equal
  apply phaseBlock_symmetric m phase inverse match_b
  apply cancel_d
  calc
    (inverse * m.c) * m.d = inverse * (m.c * m.d) := mul_assoc _ _ _
    _ = inverse * (m.b * m.g) := by rw [cross]
    _ = (inverse * m.b) * m.g := (mul_assoc _ _ _).symm
    _ = (m.d * phase) * m.g := by rw [match_b]
    _ = (m.g * phase) * m.d := by
      calc
        (m.d * phase) * m.g = m.g * (m.d * phase) := mul_comm _ _
        _ = m.g * (phase * m.d) := congrArg (fun x => m.g * x) (mul_comm _ _)
        _ = (m.g * phase) * m.d := (mul_assoc _ _ _).symm

theorem symmetric_of_equal_cofactors_pivot13 [Sub A] [Mul A]
    (cancel_sub_right : ∀ x y z : A, x - z = y - z → x = y)
    (mul_assoc : ∀ x y z : A, (x * y) * z = x * (y * z))
    (mul_comm : ∀ x y : A, x * y = y * x)
    (m : MatchedBlock A) (phase inverse : A)
    (cancel_g : ∀ x y : A, x * m.g = y * m.g → x = y)
    (cofactors_equal : cofactor23 m = cofactor32 m)
    (match_c : inverse * m.c = m.g * phase) :
    ∀ i j : Fin 3, entry (phaseBlock m phase inverse) i j =
      entry (phaseBlock m phase inverse) j i := by
  have cross := cross_product_of_equal_cofactors cancel_sub_right m cofactors_equal
  apply phaseBlock_symmetric m phase inverse _ match_c
  apply cancel_g
  calc
    (inverse * m.b) * m.g = inverse * (m.b * m.g) := mul_assoc _ _ _
    _ = inverse * (m.c * m.d) := by rw [cross]
    _ = (inverse * m.c) * m.d := (mul_assoc _ _ _).symm
    _ = (m.g * phase) * m.d := by rw [match_c]
    _ = (m.d * phase) * m.g := by
      calc
        (m.g * phase) * m.d = m.d * (m.g * phase) := mul_comm _ _
        _ = m.d * (phase * m.g) := congrArg (fun x => m.d * x) (mul_comm _ _)
        _ = (m.d * phase) * m.g := (mul_assoc _ _ _).symm

section Quaternion

open LOCC.Clifford

def quaternionTranspose (a : Matrix 4) : Matrix 4 := fun i j => a j i

def signedPermutation (images : Fin 4 → Fin 4) (signs : Fin 4 → Int) : Matrix 4 :=
  fun i j => if i = images j then (signs j, 0) else (0, 0)

/-- Left multiplication by i, j and k in the ordered basis (1,i,j,k). -/
def leftI : Matrix 4 :=
  signedPermutation (fun j => if j = 0 then 1 else if j = 1 then 0 else if j = 2 then 3 else 2)
    (fun j => if j = 0 ∨ j = 2 then 1 else -1)

def leftJ : Matrix 4 :=
  signedPermutation (fun j => if j = 0 then 2 else if j = 1 then 3 else if j = 2 then 0 else 1)
    (fun j => if j = 0 ∨ j = 3 then 1 else -1)

def leftK : Matrix 4 :=
  signedPermutation (fun j => if j = 0 then 3 else if j = 1 then 2 else if j = 2 then 1 else 0)
    (fun j => if j = 0 ∨ j = 1 then 1 else -1)

def compress (a : Matrix 4) : Matrix 3 := fun i j =>
  a ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩

def crossForm (axis : Fin 3) : Matrix 3 := fun i j =>
  if i.val = (axis.val + 2) % 3 ∧ j.val = (axis.val + 1) % 3 then (1, 0)
  else if i.val = (axis.val + 1) % 3 ∧ j.val = (axis.val + 2) % 3 then (-1, 0)
  else (0, 0)

theorem quaternion_product_sign :
    ∀ i j : Fin 4, compose (quaternionTranspose leftI) leftJ i j = neg (leftK i j) := by
  decide

theorem quaternion_compressions :
    ∀ i j : Fin 3, compress leftI i j = crossForm 0 i j ∧
      compress leftJ i j = crossForm 1 i j ∧ compress leftK i j = crossForm 2 i j := by
  decide

/-- Diagonal factors D₁ and D₂ in the three-dimensional compression. -/
def phaseDiagonal (axis : Fin 3) (phase : Gaussian) (i : Fin 3) : Gaussian :=
  if i = axis then phase else (1, 0)

theorem phase_fixes_own_cross_form (phase : Gaussian) :
    ∀ i j : Fin 3,
      mul (crossForm 0 i j) (phaseDiagonal 0 phase j) = crossForm 0 i j ∧
      mul (crossForm 1 i j) (phaseDiagonal 1 phase j) = crossForm 1 i j := by
  intro i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
    subst i <;> subst j <;> simp [crossForm, phaseDiagonal, mul]

theorem phased_third_cross_form (d e : Gaussian) :
    ∀ i j : Fin 3,
      mul (mul (conj (phaseDiagonal 0 d i)) (crossForm 2 i j))
          (phaseDiagonal 1 e j) =
        if i = 0 ∧ j = 1 then neg (mul (conj d) e)
        else if i = 1 ∧ j = 0 then (1, 0) else (0, 0) := by
  intro i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
    subst i <;> subst j <;>
    simp [crossForm, phaseDiagonal, mul, conj, neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_mul, Int.neg_neg]

end Quaternion

end LOCC.HollowExtension
