import Clifford

namespace LOCC.FeedbackCenter

open LOCC.Clifford

def adjoint (a : Matrix n) : Matrix n := fun i j => conj (a j i)

def scale (s : Int) (a : Matrix n) : Matrix n := fun i j => mul (s, 0) (a i j)

def diagonalConjugate (z : Gaussian) : Matrix 2 := fun i j =>
  if i = j then if i = 0 then z else conj z else (0, 0)

/-- Encodings in tag-first order, multiplied by 25. -/
def encoding (i : Fin 3) : Matrix 4 :=
  if i = 0 then scale 25 identity
  else if i = 1 then tensor (diagonalConjugate (15, 20)) Z
  else tensor (diagonalConjugate (-7, 24)) X

def crossNumerator : Matrix 2 := fun i j =>
  if i = 0 then if j = 0 then (876, -1) else (-12, -6)
  else if j = 0 then (14, 21) else (890, 6)

/-- The numerator of the effect whose block diagonal is the identity. -/
def effectNumerator : Matrix 4 := fun i j =>
  if i.val < 2 then
    if j.val < 2 then scale 1000 identity i j
    else crossNumerator ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
  else
    if j.val < 2 then adjoint crossNumerator ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
    else scale 1000 identity i j

def tagSign : Matrix 4 := tensor Z identity

def complementNumerator : Matrix 4 := fun i j =>
  add (scale 2000 identity i j) (neg (effectNumerator i j))

theorem encoding_unitary_scaled :
    ∀ (label : Fin 3) (i j : Fin 4),
      compose (encoding label) (adjoint (encoding label)) i j = scale 625 identity i j := by
  decide

theorem effect_hermitian :
    ∀ (i j : Fin 4), adjoint effectNumerator i j = effectNumerator i j := by
  decide

theorem complement_hermitian :
    ∀ (i j : Fin 4), adjoint complementNumerator i j = complementNumerator i j := by
  decide

theorem tag_involution :
    ∀ i j : Fin 4, compose tagSign tagSign i j = identity i j := by
  decide

theorem tag_commutes :
    ∀ (label : Fin 3) (i j : Fin 4),
      compose tagSign (encoding label) i j = compose (encoding label) tagSign i j := by
  decide

theorem tag_conjugates_effect :
    ∀ (i j : Fin 4),
      compose (compose tagSign effectNumerator) tagSign i j = complementNumerator i j := by
  decide

theorem effect_orthogonality_traces :
    ∀ left right : Fin 3, left ≠ right →
      trace (compose (compose (encoding left) effectNumerator) (adjoint (encoding right))) =
        (0, 0) := by
  decide

theorem complement_orthogonality_traces :
    ∀ left right : Fin 3, left ≠ right →
      trace (compose (compose (encoding left) complementNumerator) (adjoint (encoding right))) =
        (0, 0) := by
  decide

/-- Numerator of the two-by-two Schur complement I - C†C, scaled by 10⁶. -/
def schurNumerator : Matrix 2 := fun i j =>
  add (scale 1000000 identity i j)
    (neg (add (mul (adjoint crossNumerator i 0) (crossNumerator 0 j))
              (mul (adjoint crossNumerator i 1) (crossNumerator 1 j))))

theorem schur_positive_minors :
    0 < (schurNumerator 0 0).1 ∧
      0 < (add (mul (schurNumerator 0 0) (schurNumerator 1 1))
               (neg (mul (schurNumerator 0 1) (schurNumerator 1 0)))).1 := by
  decide

end LOCC.FeedbackCenter
