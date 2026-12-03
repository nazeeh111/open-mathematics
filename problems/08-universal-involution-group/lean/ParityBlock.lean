import ParityBlockChecked

namespace UniversalInvolutionGroup.ParityBlock

open RankThreeKernelModel (Vertex parity table model)
open RankThreeExact

private theorem row_sound (i : Nat) (h : rowOK i = true) (hx : smallWeight (index i)) :
    covered (index i) := by
  unfold rowOK at h
  dsimp only at h
  rw [decide_eq_true hx] at h
  simp only [Bool.not_true, Bool.false_or] at h
  split at h
  · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr (Or.inl ⟨index (witnessData i).2.1, index (witnessData i).2.2.1,
      of_decide_eq_true h⟩)
  · exact Or.inr (Or.inr ⟨index (witnessData i).2.1, index (witnessData i).2.2.1,
      index (witnessData i).2.2.2, of_decide_eq_true h⟩)
  · contradiction

/-- Finite-model coverage, with actual group operations and commutators. -/
theorem model_coverage (x : Vertex) (hx : smallWeight x) :
    let G := model.groupLaws
    square G.mul x = G.one ∨
      (∃ u v, square G.mul u = G.one ∧ square G.mul v = G.one ∧
        distinctNonzero u v ∧ G.mul u v = x) ∨
      (∃ p q v, square G.mul p = G.one ∧ square G.mul q = G.one ∧
        square G.mul v = G.one ∧ distinctNonzero p q ∧ distinctNonzero p v ∧
        G.mul (G.comm p q) v = x) := by
  have hi : index x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have h := row_sound x.val (List.all_eq_true.mp certificate _ (List.mem_range.mpr x.isLt))
    (by rwa [hi])
  rw [hi] at h
  rcases h with h | h | ⟨p, q, v, hp, hq, hv, hpq, hpv, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨p, q, v, hp, hq, hv, hpq, hpv, ?_⟩)
    rw [model.groupLaws.comm_eq_square hp hq]
    exact he

private theorem index_injective {x y : Universal 3} (h : toIndex x = toIndex y) : x = y := by
  simpa only [from_index] using congrArg fromIndex h

private theorem index_one : toIndex one = model.one :=
  (lift_preserves model).1

private theorem index_mul (x y : Universal 3) :
    toIndex (mul x y) = model.mul (toIndex x) (toIndex y) :=
  (lift_preserves model).2.2.1 x y

private theorem index_inv (x : Universal 3) :
    toIndex (inv x) = model.inv (toIndex x) :=
  (lift_preserves model).2.2.2 x

private theorem index_comm (x y : Universal 3) :
    toIndex ((canonical 3).groupLaws.comm x y) = model.groupLaws.comm (toIndex x) (toIndex y) := by
  change toIndex (mul (inv x) (mul (inv y) (mul x y))) =
    model.mul (model.inv (toIndex x)) (model.mul (model.inv (toIndex y))
      (model.mul (toIndex x) (toIndex y)))
  simp only [index_mul, index_inv]

private theorem index_square {x : Universal 3} (h : square model.mul (toIndex x) = model.one) :
    square mul x = one := by
  apply index_injective
  simpa only [square, index_mul, index_one] using h

/-- Conjugating by a square-one element preserves the parity of a witness. -/
theorem square_one_conjugation_parity (p q : Universal 3) (hq : square mul q = one) :
    parity (toIndex ((canonical 3).groupLaws.conj p q)) = parity (toIndex p) := by
  have hqi : inv q = q := (canonical 3).groupLaws.inverse_unique hq
  change parity (toIndex (mul (inv q) (mul p q))) = parity (toIndex p)
  rw [hqi, index_mul, index_mul]
  change parity (product (toIndex q) (product (toIndex p) (toIndex q))) = _
  unfold product
  rw [RankThreeKernelModel.parityMul, RankThreeKernelModel.parityMul,
    Nat.xor_comm (parity (toIndex p)), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- All weight-one and weight-two elements of the genuine universal group have
one of the three witness decompositions, with square-one witnesses in that group. -/
theorem universal_coverage (x : Universal 3) (hx : smallWeight (toIndex x)) :
    square mul x = one ∨
      (∃ u v, square mul u = one ∧ square mul v = one ∧
        distinctNonzero (toIndex u) (toIndex v) ∧ mul u v = x) ∨
      (∃ p q v, square mul p = one ∧ square mul q = one ∧ square mul v = one ∧
        distinctNonzero (toIndex p) (toIndex q) ∧ distinctNonzero (toIndex p) (toIndex v) ∧
        mul ((canonical 3).groupLaws.comm p q) v = x) := by
  rcases model_coverage (toIndex x) hx with h | ⟨u, v, hu, hv, hpar, he⟩ |
    ⟨p, q, v, hp, hq, hv, hpq, hpv, he⟩
  · exact Or.inl (index_square h)
  · refine Or.inr (Or.inl ⟨fromIndex u, fromIndex v, index_square ?_, index_square ?_, ?_, ?_⟩)
    · simpa only [index_from] using hu
    · simpa only [index_from] using hv
    · simpa only [index_from] using hpar
    · apply index_injective
      simpa only [index_mul, index_from] using he
  · refine Or.inr (Or.inr ⟨fromIndex p, fromIndex q, fromIndex v,
      index_square ?_, index_square ?_, index_square ?_, ?_, ?_, ?_⟩)
    · simpa only [index_from] using hp
    · simpa only [index_from] using hq
    · simpa only [index_from] using hv
    · simpa only [index_from] using hpq
    · simpa only [index_from] using hpv
    · apply index_injective
      simpa only [index_mul, index_comm, index_from] using he

end UniversalInvolutionGroup.ParityBlock
