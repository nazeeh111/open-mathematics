import PowerTrimSquare

/-!
Two tests of the exact scope of short collection. Indices in Lean
are zero-based. Both calculations use rows of the same table as the
main proof and require only the normal-form identities.
-/

namespace UniversalInvolutionGroup.PC.Power.Batch

set_option exponentiation.threshold 512

variable {A : Type} (C : Coordinates table A)

theorem coordinate_nontrivial (i : Index) : C.g i ≠ C.G.one := by
  let x : Fin (2^268) := ⟨2^i.val,(by decide +kernel : ∀ j : Index, 2^j.val < 2^268) i⟩
  have h := congrArg Fin.val (C.encode_decode x)
  intro e
  change (C.encode (repr C.G C.g (2^i.val))).val = 2^i.val at h
  rw [repr_single,e,encode_one] at h
  exact Nat.ne_of_lt (Nat.two_pow_pos _) h

theorem square_test (i j k : Index) (lt : i < j)
    (h : table.tail j i = 2^k.val) :
    square C.G.mul (C.G.mul (C.g i) (C.g j)) = C.g k ∧ C.g k ≠ C.G.one := by
  have a : square C.G.mul (C.G.mul (C.g j) (C.g i)) = C.g k := by
    rw [← C.G.comm_eq_square (C.sq j) (C.sq i),C.row j i lt,h,repr_single]
  have b := congrArg C.G.inv a
  rw [square,C.G.inv_mul,C.G.inv_mul,C.G.inverse_unique (C.sq i),
    C.G.inverse_unique (C.sq j),C.G.inverse_unique (C.sq k)] at b
  exact ⟨b,coordinate_nontrivial C k⟩

/-- An arbitrary word can have a mark and a weight-nine term whose
interaction contributes a nonzero square in weight ten. -/
theorem mark_test :
    table.weight 2 = 1 ∧ table.weight 224 = 9 ∧
    square C.G.mul (C.G.mul (C.g 2) (C.g 224)) = C.g 262 ∧ C.g 262 ≠ C.G.one :=
  ⟨by decide +kernel,by decide +kernel,square_test C 2 224 262 (by decide) (by decide +kernel)⟩

/-- Even when all marks vanish, dropping weight eight can change
the square. -/
theorem eighth_test :
    table.weight 8 = 2 ∧ table.weight 164 = 8 ∧
    square C.G.mul (C.G.mul (C.g 8) (C.g 164)) = C.g 259 ∧ C.g 259 ≠ C.G.one :=
  ⟨by decide +kernel,by decide +kernel,square_test C 8 164 259 (by decide) (by decide +kernel)⟩

#print axioms mark_test
#print axioms eighth_test
end UniversalInvolutionGroup.PC.Power.Batch
