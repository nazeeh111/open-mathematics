import Direct.PolyBound

/-! Signs at zero and arbitrary postprocessing of the hidden tests. -/

open Finset Direct.PolyFlip
noncomputable section
namespace Direct.PolySign

variable {I J : Type} [Fintype I] {d : ℕ}

/-- A single strict threshold can always be implemented without a zero
on the cube. An empty positive set allows any downward shift. -/
theorem strict_test {p : (I → Bool) → ℝ} (hp : DegreeLE d p) :
    ∃ q : (I → Bool) → ℝ, DegreeLE d q ∧ (∀ z, q z ≠ 0) ∧
      ∀ z, 0 < q z ↔ 0 < p z := by
  classical
  have existsGap : ∃ b : ℝ, 0 < b ∧ ∀ z, 0 < p z → b < p z := by
    let F := univ.filter (fun z => 0 < p z)
    by_cases ne : F.Nonempty
    · obtain ⟨u, hu, small⟩ := exists_min_image F p ne
      have pos := (mem_filter.mp hu).2
      refine ⟨p u / 2, by linarith, fun z hz => ?_⟩
      exact lt_of_lt_of_le (by linarith) (small z (mem_filter.mpr ⟨mem_univ _, hz⟩))
    · exact ⟨1, zero_lt_one, fun z hz => (ne ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩).elim⟩
  obtain ⟨b, pos, sep⟩ := existsGap
  refine ⟨fun z => p z - b, degree_sub hp (degree_const b), ?_, ?_⟩
  · intro z hz
    have eq : p z = b := sub_eq_zero.mp hz
    exact (sep z (by rw [eq]; exact pos)).ne eq.symm
  intro z
  exact ⟨fun h => pos.trans (sub_pos.mp h), fun h => sub_pos.mpr (sep z h)⟩

variable [DecidableEq I] [Fintype J] [Nonempty J] {P : J → (I → Bool) → ℝ}

/-- No nonvanishing assumption. The output may depend on the input via
any function of the vector of tests. -/
theorem sign_map {A : Type} (hd : 1 ≤ d) (hp : ∀ j, DegreeLE d (P j))
    (u : (J → Prop) → A) (S : Finset I) (v : I → Bool) :
    ∃ x : I → Bool, (∀ i ∈ S, x i = v i) ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) ≤ degreeFee d * (d : ℝ)^(d+1) * (Fintype.card J : ℝ)^(d+2) ∧
      ∀ z, (∀ i ∈ S, z i = v i) → u (signs P z) ≠ u (signs P x) →
        1 ≤ ∑ i ∈ univ.filter (fun i => z i ≠ x i), w i := by
  choose q hq nz e using fun j => strict_test (hp j)
  have eq (z : I → Bool) : signs P z = signs q z :=
    funext fun j => propext (e j z).symm
  obtain ⟨x, hx, _, w, hw, cost, hit⟩ := fixed_list hd hq nz S v
  refine ⟨x, hx, w, hw, cost, fun z hz bad => hit z hz ?_⟩
  intro h
  exact bad (congrArg u ((eq z).trans (h.trans (eq x).symm)))

end Direct.PolySign
