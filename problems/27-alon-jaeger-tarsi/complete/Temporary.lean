import WangYang

/-!
# Removing the temporary copy from a central lift

The imported definitions `V`, `F`, `cQ` and the regrouping lemma `lA` are from
@yhay81's Lean formalization of Wang and Yang (Hexagon 2612.08926v1).
We extend the span argument in the project's `verification/Replacement.lean`
to an arbitrary central polynomial and then count the selected original labels.
-/

open AJT MvPolynomial

namespace AJT.Graded

variable {K : Type*} [CommRing K] {r : ℕ}

private lemma vanishOnSpan (e : Fin r →₀ ℕ) (Q : MvPolynomial (Fin r) K)
    {S : Set (Fin r → K)} {v : Fin r → K} (hv : v ∈ Submodule.span K S)
    (vanish : ∀ x ∈ S, coeff e (V x * Q) = 0) :
    coeff e (V v * Q) = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact vanish x hx
  | zero => rw [AJT.i5, zero_mul, coeff_zero]
  | add a b _ _ ha hb => rw [AJT.ja, add_mul, coeff_add, ha, hb, add_zero]
  | smul a b _ hb => rw [AJT.i6, mul_assoc, coeff_C_mul, hb, mul_zero]

private lemma skipHead {n : ℕ} (I : Finset (Fin (n+1))) (skip : 0 ∉ I) :
    ∃ J : Finset (Fin n), J.map (Fin.succEmb n) = I := by
  refine ⟨Finset.univ.filter (fun j : Fin n => j.succ ∈ I), ?_⟩
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [skip]
  · simp

/-- Any coefficient detected in the central space after one addition
is detected by a product of equally many original positions. That final
product need not have a spanning complement. -/
theorem removeTemporarySubset (L : List (Fin r → K)) (v : Fin r → K)
    (P : MvPolynomial (Fin r) K) (d : ℕ) (e : Fin r →₀ ℕ)
    (hP : P ∈ cQ (v :: L) d) (h : coeff e P ≠ 0) :
    ∃ J : Finset (Fin L.length), J.card = d ∧
      coeff e (∏ j ∈ J, V (L.get j)) ≠ 0 := by
  by_contra! bad
  let _ : NeZero (v :: L).length := ⟨by simp⟩
  have skip : ∀ I : Finset (Fin (v :: L).length), I.card = d → 0 ∉ I →
      coeff e (∏ i ∈ I, V ((v :: L).get i)) = 0 := by
    intro I size hI
    obtain ⟨J, rfl⟩ := skipHead (n := L.length) I hI
    rw [Finset.card_map] at size
    rw [Finset.prod_map]
    exact bad J size
  apply h
  clear h
  unfold cQ at hP
  induction hP using Submodule.span_induction with
  | zero => exact coeff_zero e
  | add a b _ _ ha hb => rw [coeff_add, ha, hb, add_zero]
  | smul a b _ hb => rw [coeff_smul, hb, smul_zero]
  | mem f hf =>
    obtain ⟨I, size, spanning, rfl⟩ := hf
    by_cases h0 : 0 ∈ I
    · rw [← Finset.mul_prod_erase I _ h0]
      have hv : (v :: L).get 0 ∈ Submodule.span K
          (Set.range fun i : {i : Fin (v :: L).length // i ∉ I} => (v :: L).get i.val) := by
        rw [spanning]
        exact Submodule.mem_top
      apply vanishOnSpan e _ hv
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      have fresh : j ∉ I.erase 0 := fun hj' => hj (Finset.mem_of_mem_erase hj')
      have ne : 0 ≠ j := fun he => hj (he ▸ h0)
      rw [← Finset.prod_insert fresh (f := fun i => V ((v :: L).get i))]
      exact skip _ (by rw [Finset.card_insert_of_notMem fresh,
        Finset.card_erase_add_one h0, size]) (by simp [ne])
    · exact skip I size h0

/-- Group the selected positions by their original labels in the tripled list. -/
theorem removeTemporary {r : ℕ} (E : List (Fin r → ZMod 5)) (v : Fin r → ZMod 5)
    (P : MvPolynomial (Fin r) (ZMod 5)) (hP : P ∈ cQ (v :: F 3 E) (r*4))
    (h : coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin r => 4)) P ≠ 0) :
    ∃ s : Fin E.length → ℕ, (∀ i, s i ≤ 3) ∧ ∑ i, s i = r*4 ∧
      coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin r => 4))
        (∏ i, (V (E.get i)) ^ (s i)) ≠ 0 := by
  obtain ⟨I, size, nz⟩ := removeTemporarySubset (F 3 E) v P _ _ hP h
  obtain ⟨s, bound, count, regroup⟩ := AJT.lA (d := 3) E I
  rw [regroup] at nz
  exact ⟨s, bound, count.trans size, nz⟩

#print axioms removeTemporarySubset
#print axioms removeTemporary

end AJT.Graded
