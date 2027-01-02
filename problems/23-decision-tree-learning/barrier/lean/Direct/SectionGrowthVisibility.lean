import Direct.SectionGrowth

/-!
# Visibility and projected rank tests

For an internal flip, the exterior square matrix is identical at its two
endpoints. The rank test therefore cannot introduce a false positive, and
every full-rank exterior matrix preserves an oriented witness. The bounds
below count pairs of words exactly. They concern the ideal matrix before
any discrepancies with the membership oracle.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Growth

abbrev Projection (r : ℕ) := Block (Fin r) r

variable {D H Y U : Type*} {r : ℕ}

theorem rowSpace_mul (A : Block D r) (P : Projection r) :
    rowSpace (A * P) = (rowSpace A).map P.vecMulLinear := by
  have rows : (A * P).row = P.vecMulLinear ∘ A.row := rfl
  rw [rowSpace, rowSpace, rows, Set.range_comp, LinearMap.map_span]

theorem rowRank_mul_le (A : Block D r) (P : Projection r) :
    rowRank (A * P) ≤ rowRank A := by
  rw [rowRank, rowSpace_mul]
  exact Submodule.finrank_map_le _ _

theorem bijective_of_full {P : Projection r} (full : rowRank P = r) :
    Function.Bijective P.vecMulLinear := by
  have onto : Function.Surjective P.vecMulLinear := by
    apply LinearMap.range_eq_top.mp
    rw [range_vecMulLinear]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    exact full
  exact ⟨LinearMap.injective_iff_surjective.mpr onto, onto⟩

theorem rowRank_mul_of_full (A : Block D r) {P : Projection r} (full : rowRank P = r) :
    rowRank (A * P) = rowRank A := by
  rw [rowRank, rowSpace_mul]
  exact (LinearEquiv.ofBijective P.vecMulLinear (bijective_of_full full)).finrank_map_eq _

theorem mul_eq_of_full {A B : Block D r} {P : Projection r} (full : rowRank P = r) :
    A * P = B * P ↔ A = B := by
  refine ⟨fun eq => ?_, fun e => by rw [e]⟩
  apply Matrix.ext
  intro i j
  have e : P.vecMulLinear (A.row i) = P.vecMulLinear (B.row i) :=
    congrArg (fun M : Block D r => M.row i) eq
  exact congrFun ((bijective_of_full full).1 e) j

theorem rowRank_of_isUnit {P : Projection r} (unit : IsUnit P) : rowRank P = r := by
  obtain ⟨Q, inv⟩ := unit.exists_right_inv
  have one : rowRank (1 : Projection r) = r := by
    apply rowRank_of_units
    exact fun j => ⟨j, funext fun _ => Matrix.one_eq_pi_single⟩
  have bound := rowRank_mul_le P Q
  rw [inv, one] at bound
  exact le_antisymm (rowRank_le _) bound

/-- Stacking actual projected slices uses one common right multiplier. -/
theorem stack_mul (L : Word H → Block D r) (P : Projection r) (C : Finset H) (h : Word H) :
    stack (fun z => L z * P) C h = stack L C h * P := rfl

variable [Fintype H]

theorem height_mul_of_full (L : Word H → Block D r) {P : Projection r}
    (full : rowRank P = r) : height (fun h => L h * P) = height L := by
  simp only [height, rowRank_mul_of_full _ full]

theorem visible_mul_of_full (L : Word H → Block D r) {P : Projection r}
    (full : rowRank P = r) : visible (fun h => L h * P) = visible L := by
  ext i
  simp only [mem_visible, height_mul_of_full L full, rowRank_mul_of_full _ full,
    ne_eq, mul_eq_of_full full]

/-- At full height the rank condition is dropped. In this case all internal
positions used by the function are recovered. -/
def target (L : Word H → Block D r) : Finset H :=
  if height L = r then relevant L else visible L

theorem target_full {L : Word H → Block D r} (full : height L = r)
    (v : U → Fin r → ℚ)
    (uses : ∀ i, ∃ h d u,
      dotProduct ((L h).row d) (v u) ≠ dotProduct ((L (flip i h)).row d) (v u)) :
    target L = univ := by
  rw [target, if_pos full]
  apply eq_univ_of_forall
  intro i
  obtain ⟨h, d, u, diff⟩ := uses i
  exact mem_relevant.mpr ⟨h, fun e => diff (by rw [e])⟩

/-- The ideal event (2) for an internal position. -/
def marks (L : Word H → Block D r) (i : H) (h : Word H) (P : Projection r) : Prop :=
  (height L = r ∨ height L ≤ rowRank (L h * P)) ∧ L h * P ≠ L (flip i h) * P

theorem marked_mem {L : Word H → Block D r} {i : H} {h : Word H} {P : Projection r}
    (hit : marks L i h P) : i ∈ target L := by
  have diff : L h ≠ L (flip i h) := fun e => hit.2 (by rw [e])
  by_cases full : height L = r
  · rw [target, if_pos full]
    exact mem_relevant.mpr ⟨h, diff⟩
  rw [target, if_neg full]
  exact mem_visible.mpr ⟨h, le_antisymm (rank_le_height L h)
    ((hit.1.resolve_left full).trans (rowRank_mul_le _ _)), diff⟩

theorem mark_witness {L : Word H → Block D r} {i : H} (mem : i ∈ target L) :
    ∃ h, ∀ P : Projection r, rowRank P = r → marks L i h P := by
  by_cases full : height L = r
  · rw [target, if_pos full, mem_relevant] at mem
    obtain ⟨h, diff⟩ := mem
    exact ⟨h, fun _ hp => ⟨Or.inl full, fun e => diff ((mul_eq_of_full hp).mp e)⟩⟩
  rw [target, if_neg full, mem_visible] at mem
  obtain ⟨h, rank, diff⟩ := mem
  refine ⟨h, fun _ hp => ⟨Or.inr ?_, fun e => diff ((mul_eq_of_full hp).mp e)⟩⟩
  rw [rowRank_mul_of_full _ hp, rank]

variable [Fintype Y]

def good (P : Y → Projection r) : Finset Y := univ.filter fun y => rowRank (P y) = r

def pairs (E : Word H → Y → Prop) : Finset (Word H × Y) :=
  univ.filter fun z => E z.1 z.2

/-- If one internal word works on every good exterior word, the event has
uniform probability at least `2^(-(w+T))`. All denominators have been cleared. -/
theorem pairs_mass {P : Y → Projection r} {E : Word H → Y → Prop} {w T : ℕ}
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (works : ∃ h, ∀ y, rowRank (P y) = r → E h y) :
    Fintype.card (Word H × Y) ≤ 2 ^ (w + T) * (pairs E).card := by
  obtain ⟨h, ok⟩ := works
  have lower : (good P).card ≤ (pairs E).card := by
    apply card_le_card_of_injOn (fun y => (h, y))
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _, ok y (mem_filter.mp hy).2⟩
    · intro _ _ _ _ e
      exact congrArg Prod.snd e
  unfold Word
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) width)
    (dense.trans (Nat.mul_le_mul_left _ lower))

variable [Nonempty Y]

/-- A threshold at most the guaranteed witness mass accepts exactly the
properties which have a good-word witness whenever they occur at all. -/
theorem threshold_iff {P : Y → Projection r} {E : Word H → Y → Prop} {w T n : ℕ}
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 ^ (w + T) ≤ n) {p : Prop}
    (sound : ∀ h y, E h y → p)
    (complete : p → ∃ h, ∀ y, rowRank (P y) = r → E h y) :
    Fintype.card (Word H × Y) ≤ n * (pairs E).card ↔ p := by
  constructor
  · intro many
    have pos : 0 < (pairs E).card := Nat.pos_of_mul_pos_left
      (lt_of_lt_of_le Fintype.card_pos many)
    obtain ⟨⟨h, y⟩, hit⟩ := card_pos.mp pos
    exact sound h y (mem_filter.mp hit).2
  · intro hp
    exact (pairs_mass width dense (complete hp)).trans (Nat.mul_le_mul_right _ threshold)

/-- Testing rank at level `k` exactly determines whether it is attainable.
With `stack L C` and `k = height L + 1` this is the component growth test. -/
theorem rank_threshold (L : Word H → Block D r) {P : Y → Projection r} {w T n : ℕ}
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 ^ (w + T) ≤ n) (k : ℕ) :
    Fintype.card (Word H × Y) ≤ n * (pairs fun h y => k ≤ rowRank (L h * P y)).card ↔
      k ≤ height L := by
  apply threshold_iff width dense threshold
  · exact fun h y le => (le.trans (rowRank_mul_le _ _)).trans (rank_le_height L h)
  · intro le
    obtain ⟨h, eq⟩ := attains_height L
    refine ⟨h, fun y hp => ?_⟩
    rw [rowRank_mul_of_full _ hp, eq]
    exact le

/-- Testing internal positions with the projected matrices. -/
def tested (L : Word H → Block D r) (P : Y → Projection r) (n : ℕ) : Finset H :=
  univ.filter fun i => Fintype.card (Word H × Y) ≤
    n * (pairs fun h y => marks L i h (P y)).card

theorem tested_eq_target (L : Word H → Block D r) {P : Y → Projection r} {w T n : ℕ}
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 ^ (w + T) ≤ n) : tested L P n = target L := by
  ext i
  simp only [tested, mem_filter, mem_univ, true_and]
  apply threshold_iff width dense threshold
  · exact fun _ _ hit => marked_mem hit
  · intro hi
    obtain ⟨h, ok⟩ := mark_witness hi
    exact ⟨h, fun y hp => ok (P y) hp⟩

/-- Combining (2) and (3), the next projected rank test succeeds after moving
the tested internal positions into the row index. -/
theorem tested_growth {L : Word H → Block D r} {P : Y → Projection r} {w T n : ℕ}
    (width : Fintype.card H ≤ w) (dense : Fintype.card Y ≤ 2 ^ T * (good P).card)
    (threshold : 2 ^ (w + T) ≤ n) (full : rowRank (allRows L) = r) (below : height L < r) :
    Fintype.card (Word H × Y) ≤ n *
      (pairs fun h y => height L < rowRank (stack L (tested L P n) h * P y)).card := by
  rw [tested_eq_target L width dense threshold, target, if_neg (ne_of_lt below)]
  exact (rank_threshold _ width dense threshold (height L + 1)).mpr (growth full below)

end Direct.Section.Growth
