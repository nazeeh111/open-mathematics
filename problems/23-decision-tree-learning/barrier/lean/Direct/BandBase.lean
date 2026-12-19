import Direct.BandParity

/-! An explicit tree of height r achieves advantage at least 2^(-r) at real degree at most r, for r positive. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] {S U X : Finset I} {i : I}
  {f : Map I ℚ} {r : ℕ} {T : UniformBarrier.Tree I}

theorem away (h : Disjoint (insert i U) X) : Disjoint U X :=
  Disjoint.mono_left (subset_insert _ _) h

theorem more (h : Disjoint (insert i U) X) (a : i ∉ U) :
    Disjoint U (insert i X) := by
  rw [disjoint_left]
  intro j hj hj'
  rcases mem_insert.mp hj' with rfl|b
  · exact a hj
  exact disjoint_left.mp (away h) hj b

theorem gap_insert (u : i ∉ U) (f : Map I ℚ) (T : UniformBarrier.Tree I) :
    gap (insert i U) X f T = gap U X f T + gap U (insert i X) f T := by
  simp only [gap,sum_powerset_insert u,insert_union,union_insert]

theorem extend_gap (st : ∀ X, Disjoint S X →
      2*(2:ℚ)^S.card ≤ 2^r * gap S X f T) (V : Finset I)
    (d : Disjoint S V) (h : Disjoint (S ∪ V) X) :
    2*(2:ℚ)^(S ∪ V).card ≤ 2^r * gap (S ∪ V) X f T := by
  induction V using Finset.induction_on generalizing X with
  | empty => simpa using st X (by simpa using h)
  | @insert j V hj ih =>
    have b : Disjoint S V := Disjoint.mono_right (subset_insert _ _) d
    have a : j ∉ S ∪ V := by
      intro m
      exact disjoint_left.mp d ((mem_union.mp m).resolve_right hj) (mem_insert_self _ _)
    rw [union_insert] at h ⊢
    rw [gap_insert a,card_insert_of_not_mem a,pow_succ]
    linarith only [ih b (away h),ih b (more h a)]

theorem integral (T : UniformBarrier.Tree I) (S : Finset I) :
    ∃ a : ℤ, cf (observe ℚ T) S = a := by
  refine ⟨∑ Y ∈ S.powerset,
    if T.run (point Y) then (-1:ℤ)^(S.card-Y.card) else 0, ?_⟩
  rw [Int.cast_sum]
  unfold cf
  apply sum_congr rfl
  intro Y _
  cases h : T.run (point Y) <;> simp [observe,h]

theorem choice_sign (nz : cf (observe ℚ T) S ≠ 0) :
    ∃ z : ℚ, (z = -1 ∨ z = 1) ∧ 1 ≤ z*cf (observe ℚ T) S := by
  obtain ⟨a,e⟩ := integral T S
  rw [e] at nz ⊢
  have nn : a ≠ 0 := by exact_mod_cast nz
  rcases lt_or_gt_of_ne nn with h|h
  · refine ⟨-1,Or.inl rfl,?_⟩
    rw [neg_one_mul]
    exact_mod_cast (show 1 ≤ -a by omega)
  refine ⟨1,Or.inr rfl,?_⟩
  rw [one_mul]
  exact_mod_cast (show 1 ≤ a by omega)

theorem from_top (sub : S.card ≤ r) (s : S.Nonempty)
    (nz : cf (observe ℚ T) S ≠ 0) (b : Below (S.card+1) (observe ℚ T)) :
    ∃ L : UniformBarrier.Tree I, height L ≤ r ∧ Accurate r (observe ℚ T) L := by
  obtain ⟨z,hz,e⟩ := choice_sign nz
  obtain ⟨L,l,t⟩ := parity S z hz
  refine ⟨L,t.trans sub,?_⟩
  intro U X c h
  have st (Y : Finset I) (d : Disjoint S Y) :
      2*(2:ℚ)^S.card ≤ 2^r * gap S Y (observe ℚ T) L := by
    rw [parity_base s b d l]
    have le : (2:ℚ)^S.card ≤ 2^r :=
      pow_le_pow_right₀ (by norm_num) sub
    have gain := mul_le_mul_of_nonneg_left e (show (0:ℚ) ≤ 2^r by positivity)
    linarith
  have eq := union_sdiff_of_subset (c _ nz)
  have w := extend_gap st (U \ S) (show Disjoint S (U \ S) from
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a) (X := X) (by rwa [eq])
  rwa [eq] at w

theorem base (pos : 0 < r) (b : Below (r+1) (observe ℚ T)) :
    ∃ L : UniformBarrier.Tree I, height L ≤ r ∧ Accurate r (observe ℚ T) L := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : Below 1 (observe ℚ T)
    · let L : UniformBarrier.Tree I := .leaf (T.run (point ∅))
      have e : ∀ Y, observe ℚ L Y = observe ℚ T Y := fun Y => (flat h Y).symm
      refine ⟨L,by simp [L,height],?_⟩
      intro U X _ _
      have d : gap U X (observe ℚ T) L = 2^U.card := by
        unfold gap
        have a : signVal (observe ℚ L) = signVal (observe ℚ T) := by
          rw [funext e]
        simp [a,signs]
      rw [d]
      exact mul_le_mul_of_nonneg_right (by
        simpa using (pow_le_pow_right₀ (a := (2:ℚ)) (by norm_num) pos)) (by positivity)
    by_cases w : Below r (observe ℚ T)
    · have z : 0 < r-1 := by
        by_contra bad
        have rr : r = 1 := by omega
        exact h (rr ▸ w)
      have a : Below (r-1+1) (observe ℚ T) := by rwa [Nat.sub_add_cancel pos]
      obtain ⟨L,l,m⟩ := ih (r-1) (by omega) z a
      refine ⟨L,by omega,?_⟩
      intro U X c d
      have g := m U X c d
      rw [show r = r-1+1 by omega,pow_succ]
      linarith [show (0:ℚ) ≤ 2*(2:ℚ)^U.card by positivity]
    unfold Below at w
    push_neg at w
    obtain ⟨S,s,n⟩ := w
    have t : S.card ≤ r := le_of_not_gt fun v => n (b S v)
    apply from_top t (card_pos.mp (pos.trans_le s)) n
    exact b.weaken (by omega)

end Direct.Band
