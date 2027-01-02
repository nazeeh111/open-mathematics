import Direct.SectionMaskRows

/-!
# The local and full comparisons pass on exactly the same inputs

Below the last stage, replacing a tall block by all its thresholded
`k`-tuples of rows might change the rank of a comparison above `k`.
It cannot change which side of `k` that rank lies on. This result requires
no rank cap, no factorization and no assumption on the labels.

If the whole comparison has rank at most `k`, any side reaching `k` is
an injective projection of the paired row space. Thus any full tuple on
either side is full on every nonzero side. For the converse, extend an
individual nonzero row to a full tuple and apply the same argument to the
comparison of short blocks.
-/

open scoped Classical
noncomputable section
namespace Direct.Section.Mask

open Module

variable {I J K C : Type} [Fintype J] {k : ℕ}

/-- The row index itself can be prescribed, even if other rows have exactly
the same value. -/
theorem pick_through_row {A : Matrix I J ℚ} (pos : 0 < k) (high : k ≤ rowRank A)
    {i : I} (nz : A.row i ≠ 0) :
    ∃ (d : Fin k → I) (j : Fin k), d j = i ∧ rowRank (pick A d) = k := by
  have one : LinearIndepOn ℚ id {A.row i} := (linearIndepOn_singleton_iff ℚ).mpr nz
  have sub : {A.row i} ⊆ Set.range A.row := Set.singleton_subset_iff.mpr ⟨i, rfl⟩
  obtain ⟨T, inside, point, spans, independent⟩ := exists_linearIndepOn_id_extension one sub
  have li : LinearIndependent ℚ (Subtype.val : T → (J → ℚ)) := independent
  letI : Finite T := li.finite
  letI : Fintype T := Fintype.ofFinite T
  have size : k ≤ Fintype.card T := by
    have le : rows A ≤ Submodule.span ℚ T := Submodule.span_le.mpr spans
    have dim := finrank_span_eq_card li
    rw [Subtype.range_coe] at dim
    exact high.trans ((Submodule.finrank_mono le).trans_eq dim)
  let t : T := ⟨A.row i, point (Set.mem_singleton _)⟩
  let j : Fin k := ⟨0, pos⟩
  let base := (Fintype.equivFin T).symm ∘ Fin.castLE size
  let chosen := Equiv.swap (base j) t
  let e := chosen ∘ base
  have inj : Function.Injective e :=
    chosen.injective.comp ((Fintype.equivFin T).symm.injective.comp (Fin.castLE_injective size))
  have atj : e j = t := Equiv.swap_apply_left _ _
  have representative (x : T) : ∃ a, A.row a = x.val := inside x.property
  choose a ha using representative
  let d : Fin k → I := fun b => if b = j then i else a (e b)
  refine ⟨d, j, if_pos rfl, ?_⟩
  have eq : (pick A d).row = Subtype.val ∘ e := by
    funext b
    change A.row (d b) = (e b).val
    by_cases same : b = j
    · subst b
      rw [atj]
      simp [t, d]
    · simp [d, same, ha]
  rw [rowRank, rows, eq, finrank_span_eq_card (li.comp e inj), Fintype.card_fin]

private theorem gate_le (k : ℕ) (A : Matrix I J ℚ) : rowRank (gate k A) ≤ rowRank A := by
  apply Submodule.finrank_mono
  unfold gate
  split
  · exact le_rfl
  · exact rows_le fun _ => (rows A).zero_mem

private theorem high_gate (hk : k ≠ Fintype.card J) {A : Matrix I J ℚ}
    (nz : gate k A ≠ 0) : k ≤ rowRank (gate k A) := by
  unfold gate at nz ⊢
  split
  · rename_i keep
    exact keep.resolve_left hk
  · exact (nz (by rename_i drop; rw [if_neg drop])).elim

private theorem high_both (hk : k ≠ Fintype.card J) (F : C → Matrix I J ℚ)
    (c : C) (d : Fin k → I) (nz : pick (gate k (F c)) d ≠ 0) :
    k ≤ rowRank (filtered k F) ∧ k ≤ rowRank (filtered k (tuples k F)) := by
  have nonzero : gate k (F c) ≠ 0 := by
    intro zero
    exact nz (by rw [zero]; rfl)
  have high := high_gate hk nonzero
  refine ⟨high.trans (Submodule.finrank_mono
    (rows_block_le (fun a => gate k (F a)) c)), ?_⟩
  obtain ⟨a, rank⟩ := (le_rowRank_iff _ k).mp high
  have lower : k ≤ rowRank (gate k (pick (F c) a)) := by
    rw [← gate_pick_gate, gate, if_pos (Or.inr rank.ge), rank]
  exact lower.trans (Submodule.finrank_mono
    (rows_block_le (fun p => gate k (tuples k F p)) (c, a)))

private theorem projection {A : Matrix I (J ⊕ J) ℚ} {B : Matrix K (J ⊕ J) ℚ}
    {X : Matrix I J ℚ} {Y : Matrix K J ℚ}
    (cap : rowRank A ≤ k) (part : rows B ≤ rows A) (high : k ≤ rowRank B)
    (f : (J ⊕ J → ℚ) →ₗ[ℚ] (J → ℚ))
    (whole : ∀ i, f (A.row i) = X.row i) (piece : ∀ i, f (B.row i) = Y.row i)
    (reach : k ≤ rowRank X) : k ≤ rowRank Y := by
  have inj : Set.InjOn f (rows A) := by
    by_contra drop
    rw [rowRank, rows_map A X f whole] at reach
    exact not_lt_of_ge reach ((finrank_map_lt_of_not_injOn drop).trans_le cap)
  rw [rowRank, rows_map B Y f piece, finrank_map_eq_of_injOn (inj.mono part)]
  exact high

/-- The same implication works whether `op` keeps the tuple or has already
thresholded it. -/
private theorem synchronized {A B : Matrix I J ℚ} {X Y : Matrix K J ℚ}
    (op : Matrix K J ℚ → Matrix K J ℚ)
    (fix : ∀ Z, k ≤ rowRank Z → op Z = Z) (le : ∀ Z, rowRank (op Z) ≤ rowRank Z)
    (cap : rowRank (pair A B) ≤ k) (part : rows (pair (op X) (op Y)) ≤ rows (pair A B))
    (left : X ≠ 0 → k ≤ rowRank A) (right : Y ≠ 0 → k ≤ rowRank B)
    (high : k ≤ rowRank X ∨ k ≤ rowRank Y) :
    gate k X = X ∧ gate k Y = Y := by
  let f := LinearMap.funLeft ℚ ℚ (Sum.inl : J → J ⊕ J)
  let g := LinearMap.funLeft ℚ ℚ (Sum.inr : J → J ⊕ J)
  have large : k ≤ rowRank (pair (op X) (op Y)) := by
    rcases high with hx | hy
    · have hit : k ≤ rowRank (op X) := by rw [fix X hx]; exact hx
      rw [rowRank, rows_map (pair (op X) (op Y)) (op X) f (fun _ => rfl)] at hit
      exact hit.trans (Submodule.finrank_map_le _ _)
    · have hit : k ≤ rowRank (op Y) := by rw [fix Y hy]; exact hy
      rw [rowRank, rows_map (pair (op X) (op Y)) (op Y) g (fun _ => rfl)] at hit
      exact hit.trans (Submodule.finrank_map_le _ _)
  constructor
  · by_cases h : X = 0
    · rw [h, gate_zero]
    have reach : k ≤ rowRank (op X) :=
      projection cap part large f (fun _ => rfl) (fun _ => rfl) (left h)
    exact if_pos (Or.inr (reach.trans (le X)))
  · by_cases h : Y = 0
    · rw [h, gate_zero]
    have reach : k ≤ rowRank (op Y) :=
      projection cap part large g (fun _ => rfl) (fun _ => rfl) (right h)
    exact if_pos (Or.inr (reach.trans (le Y)))

private theorem short_le_of_tall_le (hk : k ≠ Fintype.card J) (L M : C → Matrix I J ℚ)
    (cap : rowRank (pair (filtered k L) (filtered k M)) ≤ k) :
    rowRank (pair (filtered k (tuples k L)) (filtered k (tuples k M))) ≤ k := by
  refine le_trans (Submodule.finrank_mono ?_) cap
  apply rows_le
  rintro ⟨⟨c, d⟩, i⟩
  let X := pick (gate k (L c)) d
  let Y := pick (gate k (M c)) d
  have part : rows (pair X Y) ≤ rows (pair (filtered k L) (filtered k M)) :=
    rows_le fun j => row_mem _ (c, d j)
  change (pair (gate k (pick (L c) d)) (gate k (pick (M c) d))).row i ∈ _
  rw [← gate_pick_gate k (L c) d, ← gate_pick_gate k (M c) d]
  by_cases high : k ≤ rowRank X ∨ k ≤ rowRank Y
  · obtain ⟨ex, ey⟩ := synchronized (X := X) (Y := Y) id (fun _ _ => rfl)
      (fun _ => le_rfl) cap part (fun nz => (high_both hk L c d nz).1)
      (fun nz => (high_both hk M c d nz).1) high
    rw [ex, ey]
    exact part (row_mem _ i)
  · have zeroX : gate k X = 0 := if_neg fun h => high (.inl (h.resolve_left hk))
    have zeroY : gate k Y = 0 := if_neg fun h => high (.inr (h.resolve_left hk))
    rw [zeroX, zeroY]
    have zero : (pair (0 : Matrix (Fin k) J ℚ) 0).row i = 0 := by
      funext j
      cases j <;> rfl
    rw [zero]
    exact Submodule.zero_mem _

private theorem tall_le_of_short_le (pos : 0 < k) (hk : k ≠ Fintype.card J)
    (L M : C → Matrix I J ℚ)
    (cap : rowRank (pair (filtered k (tuples k L)) (filtered k (tuples k M))) ≤ k) :
    rowRank (pair (filtered k L) (filtered k M)) ≤ k := by
  refine le_trans (Submodule.finrank_mono ?_) cap
  apply rows_le
  rintro ⟨c, i⟩
  have through (A : Matrix I J ℚ) (nz : (gate k A).row i ≠ 0) :
      ∃ (d : Fin k → I) (j : Fin k), d j = i ∧ k ≤ rowRank (pick (gate k A) d) := by
    have live : gate k A ≠ 0 := fun h => nz (by rw [h]; rfl)
    obtain ⟨d, j, through, rank⟩ := pick_through_row pos (high_gate hk live) nz
    exact ⟨d, j, through, rank.ge⟩
  by_cases none : (gate k (L c)).row i = 0 ∧ (gate k (M c)).row i = 0
  · have zero : (pair (filtered k L) (filtered k M)).row (c, i) = 0 := by
      funext j
      cases j with
      | inl a => exact congrFun none.1 a
      | inr a => exact congrFun none.2 a
    rw [zero]
    exact Submodule.zero_mem _
  obtain ⟨d, j, eq, high⟩ : ∃ (d : Fin k → I) (j : Fin k), d j = i ∧
      (k ≤ rowRank (pick (gate k (L c)) d) ∨ k ≤ rowRank (pick (gate k (M c)) d)) := by
    by_cases hl : (gate k (L c)).row i = 0
    · obtain ⟨d, j, hd, large⟩ := through (M c) (fun h => none ⟨hl, h⟩)
      exact ⟨d, j, hd, .inr large⟩
    · obtain ⟨d, j, hd, large⟩ := through (L c) hl
      exact ⟨d, j, hd, .inl large⟩
  let X := pick (gate k (L c)) d
  let Y := pick (gate k (M c)) d
  have part : rows (pair (gate k X) (gate k Y)) ≤
      rows (pair (filtered k (tuples k L)) (filtered k (tuples k M))) := by
    unfold X Y
    rw [gate_pick_gate, gate_pick_gate]
    exact rows_le fun t => row_mem _ ((c, d), t)
  obtain ⟨ex, ey⟩ := synchronized (X := X) (Y := Y) (gate k)
    (fun _ h => if_pos (Or.inr h)) (gate_le k) cap part
    (fun nz => (high_both hk L c d nz).2) (fun nz => (high_both hk M c d nz).2) high
  rw [ex, ey] at part
  rw [← eq]
  exact part (row_mem _ j)

/-- For positive thresholds the two tests agree on arbitrary data. -/
theorem tall_iff_short (pos : 0 < k) (L M : C → Matrix I J ℚ) :
    k < rowRank (pair (filtered k L) (filtered k M)) ↔
      k < rowRank (pair (filtered k (tuples k L)) (filtered k (tuples k M))) := by
  by_cases final : k = Fintype.card J
  · subst k
    rw [tuples_final L M pos, filtered_final, filtered_final]
  rw [← not_le, ← not_le]
  exact not_congr ⟨short_le_of_tall_le final L M, tall_le_of_short_le pos final L M⟩

/-- The simplified full-block mask event is itself a union of local
witnesses, even on histories where the rank hypotheses fail. -/
theorem tall_iff_window (pos : 0 < k) (L M : C → Matrix I J ℚ) :
    k < rowRank (pair (filtered k L) (filtered k M)) ↔
      ∃ a : Witness k C I, rowRank (window k L M a) = k + 1 :=
  (tall_iff_short pos L M).trans (test_iff_window k L M)

end Direct.Section.Mask
