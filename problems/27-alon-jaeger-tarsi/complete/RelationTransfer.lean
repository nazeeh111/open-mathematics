import DualDensity
import Duality

/-!
# From an arbitrary relation matrix to a product in the truncated ring

The columns of B record the images of the coordinate vectors of the
label space. Suppose B is onto and every vector in its kernel is an
evaluation of the list M. A section of B splits each coordinate variable
as a substituted form from M plus a linear combination of rows of B.
The latter terms vanish against the product of the fourth powers of all
rows, in the ring truncated at fifth powers.

For an arbitrary list M the quotient by its evaluation space supplies B.
Removing zero columns then reduces survival to the top coefficient
assertion for a list of nonzero vectors with the required deficiency.
The rank-zero case uses the empty selection.
-/

noncomputable section
namespace AJT.DualCount

open Finset Module MvPolynomial WangYang

section Polynomial

variable {K I J R : Type} [Field K]

section Coordinates

private theorem single_sum [Fintype I] [DecidableEq I] (x : I → K) :
    ∑ i, x i • (Pi.single i 1 : I → K) = x := by
  simpa only [images, LinearMap.id_apply] using images_sum (LinearMap.id (R := K)) x

variable [Fintype J] [Fintype I]

private theorem lin_matrix (A : I → J → K) (x : I → K) :
    lin (fun j => ∑ i, x i * A i j) = ∑ i, C (x i) * lin (A i) := by
  simp only [lin, map_sum, map_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem lin_aeval (A : I → J → K) (x : I → K) :
    aeval (fun i => lin (A i)) (lin x) = ∑ i, C (x i) * lin (A i) := by
  simp only [lin, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X]

private theorem lin_sub (x y : J → K) : lin (x - y) = lin x - lin y := by
  simp only [lin, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]

private theorem lin_unit [DecidableEq J] (j : J) : lin (Pi.single j 1 : J → K) = X j := by
  simp [lin, Pi.single_apply, apply_ite C, ite_mul]

variable [DecidableEq J] [DecidableEq I] [Fintype R] [DecidableEq R]

private theorem coordinates (M : J → I → K) (B : (J → K) →ₗ[K] (R → K))
    (hs : Function.Surjective B) (hk : LinearMap.ker B ≤ evalSpace K M) :
    ∃ V : I → J → K, ∀ i : J, ∃ c : R → K,
      X i - aeval (fun k => lin (V k)) (lin (M i)) =
        ∑ r, C (c r) * lin (fun j => images B j r) := by
  obtain ⟨S, hS⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have sample (j : J) : ∃ f : Dual K (I → K),
      evaluation K M f = Pi.single j 1 - S (images B j) := by
    apply hk
    rw [LinearMap.mem_ker, map_sub, show B (S (images B j)) = images B j from
      LinearMap.congr_fun hS _]
    exact sub_self _
  choose f hf using sample
  let V : I → J → K := fun k j => f j (Pi.single k 1)
  refine ⟨V, fun i => ⟨fun r => S (Pi.single r 1) i, ?_⟩⟩
  rw [lin_aeval, ← lin_matrix, ← lin_matrix, ← lin_unit, ← lin_sub]
  apply congrArg lin
  funext j
  have h₁ : ∑ k, M i k * V k j = f j (M i) := by
    simpa only [V, map_sum, map_smul, smul_eq_mul] using congrArg (f j) (single_sum (M i))
  have h₂ : ∑ r, S (Pi.single r 1) i * images B j r = S (images B j) i := by
    simpa only [map_sum, map_smul, sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congrFun (congrArg S (single_sum (images B j))) i
  have h₃ : f j (M i) = (Pi.single j 1 : J → K) i - S (images B j) i := congrFun (hf j) i
  have h₄ : (Pi.single i 1 : J → K) j = (Pi.single j 1 : J → K) i := by
    simp only [Pi.single_apply, eq_comm]
  rw [Pi.sub_apply, h₁, h₂, h₃, h₄, sub_sub_cancel]

end Coordinates

section Transfer

variable [Fintype R] [Fintype J] [CharP K 5]

private theorem kills_row (B : R → J → K) (r : R) :
    Killed 5 (lin (B r) * rows B (fours R)) := by
  classical
  unfold rows
  rw [← mul_prod_erase _ _ (mem_univ r), fours_apply, ← mul_assoc, ← pow_succ']
  exact (killed_linear _).mul _

omit [Fintype J] [CharP K 5] in
private theorem replace_product (P : J → MvPolynomial J K) (Z : MvPolynomial J K)
    (h : ∀ j, Killed 5 ((X j - P j) * Z)) (s : Finset J) :
    Killed 5 (((∏ j ∈ s, X j) - ∏ j ∈ s, P j) * Z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, sub_self, zero_mul]
    exact fun _ _ => coeff_zero _
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have eq (a b c d z : MvPolynomial J K) :
        (a*b-c*d)*z = ((a-c)*z)*b + ((b-d)*z)*c := by ring
    rw [eq]
    exact ((h i).mul _).add (ih.mul _)

variable [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq R]

/-- A coefficient for the columns of B certifies survival of the product
of M. The original rows of M need not span, and B may have zero columns. -/
theorem relation_transfer (M : J → I → K) (B : (J → K) →ₗ[K] (R → K))
    (hs : Function.Surjective B) (hk : LinearMap.ker B ≤ evalSpace K M)
    (s : Finset (J × Fin 3))
    (nz : coeff (fours R) (∏ j ∈ s, lin (images B j.1)) ≠ 0) :
    ¬ Killed 5 (∏ j, lin (M j)) := by
  intro hz
  let A : R → J → K := fun r j => images B j r
  let Z := rows A (fours R)
  obtain ⟨V, hv⟩ := coordinates M B hs hk
  let P : J → MvPolynomial J K := fun j => aeval (fun k => lin (V k)) (lin (M j))
  have h (j : J) : Killed 5 ((X j - P j) * Z) := by
    obtain ⟨c, hc⟩ := hv j
    change Killed 5 ((X j - aeval (fun k => lin (V k)) (lin (M j))) * Z)
    rw [hc, sum_mul]
    apply killed_sum
    intro r _
    rw [mul_assoc, mul_comm (C _)]
    exact (kills_row A r).mul _
  have hz' := hz.map (fun k => lin (V k)) (fun k => killed_linear (V k))
  rw [map_prod] at hz'
  have total := (replace_product P Z h univ).add (hz'.mul Z)
  rw [sub_mul, sub_add_cancel] at total
  exact ambient A s nz total

/-- Choose any coordinates on the evaluation quotient. The column
coefficient in those coordinates certifies the original product. -/
theorem quotient_transfer (M : J → I → K)
    (e : ((J → K) ⧸ evalSpace K M) ≃ₗ[K] (R → K))
    (s : Finset (J × Fin 3))
    (nz : coeff (fours R) (∏ j ∈ s, lin (e (images (evalSpace K M).mkQ j.1))) ≠ 0) :
    ¬ Killed 5 (∏ j, lin (M j)) := by
  let U := evalSpace K M
  let B := e.toLinearMap.comp U.mkQ
  have hs : Function.Surjective B := e.surjective.comp U.mkQ_surjective
  have hk : LinearMap.ker B ≤ U := by
    intro x hx
    change e (U.mkQ x) = 0 at hx
    rw [map_eq_zero_iff e e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact hx
  exact relation_transfer M B hs hk s nz

end Transfer
end Polynomial

section Rank

variable {K V J : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The rank of the evaluation space takes account of lists contained in
a proper subspace of V. -/
theorem evalSpace_rank (M : J → V) :
    finrank K (evalSpace K M) = finrank K (Submodule.span K (Set.range M)) := by
  let S := Submodule.span K (Set.range M)
  have hk : LinearMap.ker (evaluation K M) = S.dualAnnihilator := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
    constructor
    · intro he
      have hs : S ≤ LinearMap.ker f := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact congrFun he j
      exact fun x hx => hs hx
    · intro h
      funext j
      exact h (M j) (Submodule.subset_span ⟨j, rfl⟩)
  have hr := (evaluation K M).finrank_range_add_finrank_ker
  rw [hk, Subspace.dual_finrank_eq] at hr
  exact Nat.add_right_cancel (hr.trans (Subspace.finrank_add_finrank_dualAnnihilator_eq S).symm)

/-- Coordinates on the quotient give a surjective relation matrix of
the exact complementary rank. -/
theorem relation_coordinates [Fintype J] (M : J → V) :
    ∃ (r : ℕ) (B : (J → K) →ₗ[K] (Fin r → K)),
      r + finrank K (Submodule.span K (Set.range M)) = Fintype.card J ∧
      Function.Surjective B ∧ LinearMap.ker B = evalSpace K M := by
  let U := evalSpace K M
  let e := (finBasis K ((J → K) ⧸ U)).equivFun
  refine ⟨_, e.toLinearMap.comp U.mkQ, ?_, e.surjective.comp U.mkQ_surjective, ?_⟩
  · rw [← evalSpace_rank, ← finrank_pi K (ι := J)]
    exact U.finrank_quotient_add_finrank
  · ext x
    rw [LinearMap.mem_ker]
    change e (U.mkQ x) = 0 ↔ x ∈ U
    rw [← map_zero e, e.injective.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

end Rank

section Reduction

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

omit [Fintype I] in
/-- Keep a finite set of labels containing all nonzero entries. -/
theorem outside_sublist (E : J → I → K) (D : Finset J) (hD : ∀ j, E j ≠ 0 → j ∈ D)
    (U : Submodule K (I → K)) : outside (fun j : D => E j) U = outside E U := by
  classical
  unfold outside
  rw [card_filter, card_filter]
  have hsum := sum_coe_sort D (fun j => if E j ∉ U then (1 : ℕ) else 0)
  refine hsum.trans (Fintype.sum_subset ?_)
  intro j hj
  apply hD
  intro h
  simp [h] at hj

omit [Fintype J] in
private theorem map_selection (E : J → I → K) (D : Finset J)
    (s : Finset (D × Fin 3))
    (nz : coeff (fours I) (∏ j ∈ s, lin (E j.1)) ≠ 0) :
    ∃ t : Finset (J × Fin 3), coeff (fours I) (∏ j ∈ t, lin (E j.1)) ≠ 0 := by
  let inc : D × Fin 3 ↪ J × Fin 3 :=
    Function.Embedding.prodMap ⟨Subtype.val, Subtype.val_injective⟩ (.refl _)
  refine ⟨s.map inc, ?_⟩
  rw [prod_map]
  exact nz

variable [CharP K 5] [DecidableEq I] [DecidableEq J]

/-- Reduction of an arbitrary list to the column coefficient problem.
Only the nonzero relation columns remain. The selected positions still
have three individually labelled copies each. -/
theorem list_reduction (M : J → I → K) (hn : ∀ i, M i ≠ 0)
    {k : ℕ} (hd : SurplusLE K M k) :
    ∃ (r : ℕ) (D : Finset J) (E : D → Fin r → K),
      r + finrank K (Submodule.span K (Set.range M)) = Fintype.card J ∧
      (∀ j, E j ≠ 0) ∧
      (∀ U : Submodule K (Fin r → K),
        2 * (finrank K (Fin r → K) - finrank K U) ≤ outside E U + k) ∧
      (∀ U : Submodule K (Fin r → K), U ≠ ⊤ → 2 ≤ outside E U) ∧
      (∀ s : Finset (D × Fin 3), coeff (fours (Fin r)) (∏ j ∈ s, lin (E j.1)) ≠ 0 →
        ¬ Killed 5 (∏ j, lin (M j))) := by
  classical
  obtain ⟨r, B, hr, hs, hk⟩ := relation_coordinates (K := K) M
  let D := univ.filter (fun j => images B j ≠ 0)
  have keep (j : J) (hj : images B j ≠ 0) : j ∈ D := mem_filter.mpr ⟨mem_univ j, hj⟩
  have bounds := image_bounds M B hs hk.ge hn hd
  refine ⟨r, D, fun j => images B j, hr, fun j => (mem_filter.mp j.property).2, ?_, ?_, ?_⟩
  · intro U
    rw [outside_sublist (images B) D keep]
    exact (bounds U).1
  · intro U hU
    rw [outside_sublist (images B) D keep]
    exact (bounds U).2 hU
  · intro s nz
    obtain ⟨t, ht⟩ := map_selection (images B) D s nz
    exact relation_transfer M B hs hk.le t ht

/-- A failed product would give a positive-rank counterexample to the
column selection assertion at the same surplus bound. Rank zero is
discharged by the empty selection. -/
theorem obstruction (M : J → I → K) (hn : ∀ i, M i ≠ 0)
    {k : ℕ} (hd : SurplusLE K M k) (hz : Killed 5 (∏ j, lin (M j))) :
    ∃ (r : ℕ) (D : Finset J) (E : D → Fin r → K), 0 < r ∧
      (∀ j, E j ≠ 0) ∧
      (∀ U : Submodule K (Fin r → K), 2 * (r - finrank K U) ≤ outside E U + k) ∧
      (∀ U : Submodule K (Fin r → K), U ≠ ⊤ → 2 ≤ outside E U) ∧
      (∀ s : Finset (D × Fin 3), coeff (fours (Fin r)) (∏ j ∈ s, lin (E j.1)) = 0) := by
  obtain ⟨r, D, E, _, he, hb, hu, ht⟩ := list_reduction M hn hd
  have hv (s : Finset (D × Fin 3)) :
      coeff (fours (Fin r)) (∏ j ∈ s, lin (E j.1)) = 0 :=
    Classical.byContradiction (fun nz => ht s nz hz)
  refine ⟨r, D, E, ?_, he, ?_, hu, hv⟩
  · by_contra! h
    have h0 : r = 0 := by omega
    subst r
    have hf : fours (Fin 0) = 0 := Finsupp.ext fun i => Fin.elim0 i
    simpa [hf] using hv ∅
  · simpa only [finrank_pi, Fintype.card_fin] using hb

end Reduction

#print axioms relation_transfer
#print axioms quotient_transfer
#print axioms evalSpace_rank
#print axioms relation_coordinates
#print axioms list_reduction
#print axioms obstruction

end AJT.DualCount
end
