import Direct.SectionMaskTransfer

/-!
# Selecting the row basis for a rejected exterior component

The eligibility event can be witnessed at one internal word. Below full
height this word already has maximal rank. At full height any maximizing
word sees every change in the exterior matrix. A basis chosen at that word
therefore preserves the change count. The same basis also gives full rank
on every good exterior word and inherits the negative test's comparison
bound. These are the three inputs to the transfer theorem.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

variable {H C U I J X : Type} [Fintype J] {k : ℕ}

/-- When the rows span the whole space, their images determine the multiplier. -/
theorem full_detects {A : Matrix I J ℚ} {P Q : Matrix J J ℚ}
    (full : rowRank A = Fintype.card J) (eq : A * P = A * Q) : P = Q := by
  have all : rows A = ⊤ := Submodule.eq_top_of_finrank_eq (full.trans (Module.finrank_pi ℚ).symm)
  have onRows : Set.EqOn P.vecMulLinear Q.vecMulLinear (Set.range A.row) := by
    rintro _ ⟨i, rfl⟩
    exact congrArg (fun M : Matrix I J ℚ => M.row i) eq
  apply Matrix.ext
  intro i j
  have member : (1 : Matrix J J ℚ).row i ∈ rows A := by rw [all]; exact Submodule.mem_top
  have same : ((1 : Matrix J J ℚ) * P).row i = ((1 : Matrix J J ℚ) * Q).row i :=
    LinearMap.eqOn_span onRows member
  rw [Matrix.one_mul, Matrix.one_mul] at same
  exact congrFun same j

/-- The matrix used by all components assigned the same row basis. -/
def basisRead (D : Matrix (Fin k) J ℚ) (P : C → U → Matrix J J ℚ)
    (c : C) (u : U) : Matrix (Fin k) J ℚ :=
  gate k (D * P c u)

variable [Fintype C] [Fintype U]

/-- The eligibility event at one internal setting. -/
def marked (k : ℕ) (L : Matrix I J ℚ) (P : C → U → Matrix J J ℚ) (σ : C → C) :
    Finset (C × U) :=
  univ.filter fun p =>
    (k = Fintype.card J ∨ k ≤ rowRank (L * P p.1 p.2)) ∧
    L * P p.1 p.2 ≠ L * P (σ p.1) p.2

theorem full_cells {D : Matrix (Fin k) J ℚ} (rank : rowRank D = k)
    (P : C → U → Matrix J J ℚ) :
    good (fun p : C × U => P p.1 p.2) ⊆ Transfer.fullCells (basisRead D P) := by
  rintro ⟨c, u⟩ hp
  have full : rowRank (P c u) = Fintype.card J := (mem_filter.mp hp).2
  have eq : rowRank (D * P c u) = k := (rowRank_mul_eq (injective_of_full full).injOn).trans rank
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  change rowRank (gate k (D * P c u)) = Fintype.card (Fin k)
  rw [gate, if_pos (Or.inr eq.ge), eq, Fintype.card_fin]

theorem marked_changes {A : Matrix I J ℚ} {d : Fin k → I}
    (cap : rowRank A ≤ k) (rank : rowRank (pick A d) = k)
    (P : C → U → Matrix J J ℚ) (σ : C → C) :
    marked k A P σ ⊆ Transfer.changes (basisRead (pick A d) P) σ := by
  rintro ⟨c, u⟩ hp
  obtain ⟨live, diff⟩ := (mem_filter.mp hp).2
  have basis : rowRank A ≤ rowRank (pick A d) := cap.trans rank.ge
  simp only [Transfer.changes, mem_filter, mem_univ, true_and]
  change gate k (pick A d * P c u) ≠ gate k (pick A d * P (σ c) u)
  refine gate_change ?_ (pick_change basis diff)
  rw [rowRank, rows_pick_mul_eq basis]
  exact live

/-- At full height every change from an arbitrary internal word is visible
at the fixed maximizing word. -/
theorem marked_full {A : Matrix I J ℚ} (full : rowRank A = Fintype.card J)
    (M : Matrix I J ℚ) (P : C → U → Matrix J J ℚ) (σ : C → C) :
    marked (Fintype.card J) M P σ ⊆ marked (Fintype.card J) A P σ := by
  rintro ⟨c, u⟩ hp
  have diff : M * P c u ≠ M * P (σ c) u := (mem_filter.mp hp).2.2
  refine mem_filter.mpr ⟨mem_univ _, Or.inl rfl, ?_⟩
  exact fun eq => diff (congrArg (M * ·) (full_detects full eq))

variable [Fintype H] {L : H → Matrix I J ℚ} {P : C → U → Matrix J J ℚ}
    {σ : C → C} {S : ℕ}

/-- Pick one ordered basis after averaging over the internal words. -/
theorem choose_basis (cap : ∀ h, rowRank (L h) ≤ k) (attain : ∃ h, rowRank (L h) = k)
    (many : Fintype.card H * Fintype.card (C × U) <
      S * ∑ h, (marked k (L h) P σ).card) :
    ∃ (h : H) (d : Fin k → I), rowRank (pick (L h) d) = k ∧
      Fintype.card (C × U) < S * (Transfer.changes (basisRead (pick (L h) d) P) σ).card := by
  obtain ⟨h, large⟩ : ∃ h, Fintype.card (C × U) < S * (marked k (L h) P σ).card := by
    by_contra none
    apply not_le_of_gt many
    rw [mul_sum]
    calc
      _ ≤ ∑ _ : H, Fintype.card (C × U) :=
        sum_le_sum fun i _ => le_of_not_gt fun lt => none ⟨i, lt⟩
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  have witness : ∃ i, rowRank (L i) = k ∧
      Fintype.card (C × U) < S * (marked k (L i) P σ).card := by
    by_cases top : k = Fintype.card J
    · obtain ⟨i, hi⟩ := attain
      subst k
      exact ⟨i, hi, large.trans_le
        (Nat.mul_le_mul_left _ (card_le_card (marked_full hi (L h) P σ)))⟩
    have pos := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt large)
    obtain ⟨⟨c, u⟩, hm⟩ := card_pos.mp pos
    have live : k ≤ rowRank (L h * P c u) := (mem_filter.mp hm).2.1.resolve_left top
    exact ⟨h, le_antisymm (cap h) (live.trans (rowRank_mul_le _ _)), large⟩
  obtain ⟨i, hi, freq⟩ := witness
  obtain ⟨d, rank⟩ := (le_rowRank_iff (L i) k).mp hi.ge
  exact ⟨i, d, rank, freq.trans_le
    (Nat.mul_le_mul_left _ (card_le_card (marked_changes (cap i) rank P σ)))⟩

variable [Nonempty H] [Nonempty U] [Fintype I] [Fintype X]
    {M : H → U → C → Matrix I J ℚ} {mix : H → H → H} {draw : X → (H × H) × U × U}
    {B : Finset U} {n R : ℕ}

/-- The same ordered basis gives all three count bounds. No rank cap is
imposed on a stack across the exterior component. -/
theorem basis_rates (cap : ∀ h, rowRank (L h) ≤ k) (attain : ∃ h, rowRank (L h) = k)
    (many : Fintype.card H * Fintype.card (C × U) <
      S * ∑ h, (marked k (L h) P σ).card)
    (dense : Fintype.card (C × U) ≤ R * (good (fun p : C × U => P p.1 p.2)).card)
    (clean : ∀ h u, u ∉ B → ∀ c, M h u c = L h * P c u)
    (few : n * B.card ≤ Fintype.card U)
    (acc : ∀ a, Accurate n draw (externalWindow k M mix a))
    (no : ¬ externalTest k n M mix draw)
    (budget : 2 * (Fintype.card (Witness k C I) + 1) *
      (Fintype.card (H × H) * (R * S)) ≤ n) (diag : ∀ h, mix h h = h) :
    ∃ (h : H) (d : Fin k → I), rowRank (pick (L h) d) = k ∧
      Fintype.card (C × U) ≤ R * (Transfer.fullCells (basisRead (pick (L h) d) P)).card ∧
      R * S * (Transfer.badPairs (basisRead (pick (L h) d) P)).card ≤
        Fintype.card U * Fintype.card U ∧
      Fintype.card (C × U) < S * (Transfer.changes (basisRead (pick (L h) d) P) σ).card := by
  obtain ⟨h, d, rank, changes⟩ := choose_basis cap attain many
  refine ⟨h, d, rank, dense.trans (Nat.mul_le_mul_left _
    (card_le_card (full_cells rank P))), ?_, changes⟩
  exact conditioned_pairs (A := fun i u c => L i * P c u)
    (fun i u hu => funext (clean i u hu)) few acc no budget h (diag h) d

/-- This finite collection contains the basis chosen for every component
at this stage. Neither the component nor the exterior test occurs here. -/
def catalog (k : ℕ) (L : H → Matrix I J ℚ) : Finset (Matrix (Fin k) J ℚ) :=
  univ.image fun p : H × (Fin k → I) => pick (L p.1) p.2

omit [Nonempty H] in
theorem pick_mem_catalog (h : H) (d : Fin k → I) :
    pick (L h) d ∈ catalog k L :=
  mem_image.mpr ⟨(h, d), mem_univ _, rfl⟩

omit [Nonempty H] in
/-- One good exterior projection encodes each ordered basis by a Boolean
array of `k` rows and `|J|` columns. -/
theorem catalog_bound (k : ℕ) {V : Matrix J J ℚ} (full : rowRank V = Fintype.card J)
    (binary : ∀ h i j, (L h * V) i j = 0 ∨ (L h * V) i j = 1) :
    (catalog k L).card ≤ 2 ^ (Fintype.card J * k) := by
  have entry (D) (mem : D ∈ catalog k L) (i : Fin k) (j : J) :
      (D * V) i j = 0 ∨ (D * V) i j = 1 := by
    obtain ⟨⟨h, d⟩, _, rfl⟩ := mem_image.mp mem
    exact binary h (d i) j
  let code (D : Matrix (Fin k) J ℚ) (i : Fin k) (j : J) := decide ((D * V) i j = 1)
  have bound : (catalog k L).card ≤ (univ : Finset (Fin k → J → Bool)).card := by
    apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
    intro A ha B hb eq
    apply Matrix.ext
    intro i j
    suffices same : V.vecMulLinear (A.row i) = V.vecMulLinear (B.row i) from
      congrFun (injective_of_full full same) j
    funext t
    change (A * V) i t = (B * V) i t
    have bit : decide ((A * V) i t = 1) = decide ((B * V) i t = 1) :=
      congrFun (congrFun eq i) t
    rcases entry A ha i t with ha' | ha' <;> rcases entry B hb i t with hb' | hb' <;>
      simp [ha', hb'] at bit ⊢
  simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
    using bound

end Direct.Section.Mask
