import Direct.SectionMaskExterior

/-!
# A common catalog for the deterministic exterior tests

A trial gives one family of coefficients. Every eligible, rejected
exterior component of allowed width gets a basis from the same small
catalog. The bounds on the sample, on erroneous column counts and on
the witness threshold are uniform over the component and the mask.
-/

open Finset
open UniformBarrier (Input)
open Direct.Fit (Regular)
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

open Growth (Word Block Projection height entries wrongColumn)

/-- One deterministic word list works under every injection of coordinates
into the ambient inputs. In particular the list can be fixed before learning
which bits belong to the internal block. -/
theorem shared_sample (d r : ℕ) {s n : ℕ} (hs : 0 < s) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ (m : ℚ) ≤ (2 * max 1 ((d : ℚ) / precision r s n)) ^ 2 ∧
      ∃ W : Fin m → Input (Fin d), ∀ (V : Type) [Fintype V] [DecidableEq V] (e : V ↪ Fin d),
        Regular (fun j i => W j (e i)) (precision r s n) := by
  let δ := precision r s n
  have pos : 0 < δ := precision_pos r hs hn
  let q := max 1 ((d : ℚ) / δ)
  obtain ⟨a, low, high⟩ := exists_nat_pow_near (show 1 ≤ q from le_max_left _ _)
    (by norm_num : (1 : ℚ) < 2)
  let K := GaloisField 2 (a + 1)
  letI : Fintype K := Fintype.ofFinite K
  have order : Fintype.card K = 2 ^ (a + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (a + 1) (Nat.succ_ne_zero _)
  have size : (d : ℚ) ≤ δ * Fintype.card K := by
    rw [order, Nat.cast_pow, Nat.cast_ofNat, mul_comm, ← div_le_iff₀ pos]
    exact (le_max_right _ _).trans high.le
  obtain ⟨χ, law⟩ := Direct.Fit.exists_bitCharacter K
  have count : Fintype.card (K × K) = (2 ^ (a + 1)) ^ 2 := by
    rw [Fintype.card_prod, order, sq]
  let idx := (Fintype.equivFinOfCardEq count).symm
  refine ⟨(2 ^ (a + 1)) ^ 2, Nat.pow_pos (Nat.pow_pos (by decide)), ?_,
    fun j => Direct.Fit.fieldSample d χ (idx j), ?_⟩
  · rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    apply pow_le_pow_left₀ (pow_nonneg zero_le_two _)
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left low zero_le_two
  · intro V _ _ e
    exact (law.regular_on e size).reindex idx

variable {H Y I X : Type} [Fintype Y] {r R : ℕ} {P : Word Y → Projection r}

private theorem exterior_dense (E : Finset Y)
    (dense : Fintype.card (Word Y) ≤ R * (Growth.good P).card) :
    Fintype.card (Word E × Shared E) ≤
      R * (good (fun z : Word E × Shared E => exteriorColumns P E z.1 z.2)).card := by
  let e := (Equiv.prodComm (Word E) (Shared E)).trans (merge E)
  have eq := Fintype.sum_equiv e
    (fun p => if rowRank (P (e p)) = r then 1 else (0 : ℕ))
    (fun y => if rowRank (P y) = r then 1 else (0 : ℕ)) (fun _ => rfl)
  have cnt : (good (fun z : Word E × Shared E => exteriorColumns P E z.1 z.2)).card =
      (Growth.good P).card := by
    simpa only [good, Growth.good, card_filter, Fintype.card_fin, exteriorColumns] using eq
  rw [cnt, Fintype.card_congr e]
  exact dense

variable [Fintype H] [Fintype I] {L : Word H → Block I r}
    {f g : I → Word H → Word Y → Fin r → Bool}

/-- The same catalog bound applies to every choice of exterior component,
since only one full-rank exterior word is needed for the encoding. -/
theorem trial_catalog (factor : ∀ h y, entries g h y = L h * P y)
    (dense : Fintype.card (Word Y) ≤ R * (Growth.good P).card) :
    (catalog (height L) L).card ≤ 2 ^ (r * r) := by
  obtain ⟨y, mem⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le dense))
  have full : rowRank (P y) = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    exact (mem_filter.mp mem).2
  have binary (h i j) : (L h * P y) i j = 0 ∨ (L h * P y) i j = 1 := by
    rw [← factor]
    simp only [entries, Matrix.of_apply]
    split <;> simp
  have result := catalog_bound (height L) full binary
  rw [Fintype.card_fin] at result
  exact result.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left r (Growth.height_le L)))

/-- A deterministic negative test gives the common-transfer rates on a
single basis. The supporting rows can be chosen after the comparison. -/
theorem deterministic_rejection [Fintype X] {s w n S : ℕ}
    {W : X → Input (Coordinates H Y)} {E : Finset Y} {D : Finset H} {σ : Word E → Word E}
    (reg : Regular W (precision r s n)) (trees : ColumnTrees s f)
    (hs : 0 < s) (hn : 0 < n) (hr : 0 < r)
    (factor : ∀ h y, entries g h y = L h * P y)
    (width : Fintype.card H ≤ w) (rows : Fintype.card I ≤ 2 ^ w) (size : E.card ≤ w)
    (dense : Fintype.card (Word Y) ≤ R * (Growth.good P).card)
    (budget : 2 * (windowBound r w + 1) * (2 ^ (2 * w) * (R * S)) ≤ n)
    (few : 2 ^ w * (n * ∑ j, (wrongColumn f g j).card) ≤ Fintype.card (Word Y))
    (many : Fintype.card (Word H) * Fintype.card (Word E × Shared E) <
      S * ∑ h, (marked (height L) (L h) (exteriorColumns P E) σ).card)
    (no : ¬ externalTest (height L) n (exteriorBlocks f E) (overwrite D)
      (fun x => (exteriorSeed E (W x)).1)) :
    ∃ A ∈ catalog (height L) L, BasisRates A (exteriorColumns P E) σ R S := by
  have assignments : Fintype.card (Word E) ≤ 2 ^ w := by
    change Fintype.card (E → Bool) ≤ 2 ^ w
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) size
  have internal : Fintype.card (Word H × Word H) ≤ 2 ^ (2 * w) := by
    change Fintype.card ((H → Bool) × (H → Bool)) ≤ 2 ^ (2 * w)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, two_mul, pow_add]
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) width
    exact Nat.mul_le_mul bound bound
  have windows := witness_count_le hr (Growth.height_le L) assignments rows
  have room := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_le_succ windows))
    (Nat.mul_le_mul_right (R * S) internal)).trans budget
  let errors := Growth.pairs fun h y => entries f h y ≠ entries g h y
  let bad := errors.image fun z => ((merge E).symm z.2).1
  have tiny : n * bad.card ≤ Fintype.card (Shared E) := by
    have err : bad.card ≤ ∑ j, (wrongColumn f g j).card :=
      card_image_le.trans (Growth.errors_le_columns f g)
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Word E))
    rw [← Fintype.card_prod, Fintype.card_congr ((Equiv.prodComm _ _).trans (merge E))]
    exact (Nat.mul_le_mul assignments (Nat.mul_le_mul_left n err)).trans few
  have clean (h : Word H) (u : Shared E) (out : u ∉ bad) (c : Word E) :
      exteriorBlocks f E h u c = L h * exteriorColumns P E c u := by
    rw [exteriorBlocks, exteriorColumns, ← factor]
    by_contra diff
    refine out (mem_image.mpr ⟨(h, merge E (u, c)), ?_, by simp⟩)
    simpa only [errors, Growth.pairs, mem_filter, mem_univ, true_and] using diff
  have diag (h : Word H) : overwrite D h h = h := Growth.write_read D h
  obtain ⟨h, d, rank, density, pairs, changes⟩ :=
    basis_rates (L := L) (Growth.rank_le_height L) (Growth.attains_height L)
      many (exterior_dense E dense) clean tiny
      (regular_external trees hs hn (Growth.height_le L) reg D E) no room diag
  exact ⟨_, pick_mem_catalog h d, rank, density, pairs, changes⟩

end Direct.Section.Mask
