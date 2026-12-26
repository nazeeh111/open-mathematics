import RowVolumes

/-!
A pair of squared row distances before and after one deletion.
The counting result bounds restorations between two fixed thresholds.
It does not formalize the subsequence or measure arguments.
-/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}

/-- Squared distance of row i to the span of the other rows of S. -/
def rowDistSq (a : ArrayR n m) (S : Sites n) (i : Fin n) : ℝ :=
  sq (pr a (S.erase i) (a i))

theorem Stable.distance_deletion (h : Stable a t) (hs : S.card ≤ m)
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    rowDistSq a S j ≤ rowDistSq a (S.erase i) j ∧
    rowDistSq a S i * rowDistSq a (S.erase i) j =
      rowDistSq a S j * rowDistSq a (S.erase j) i := by
  let T := (S.erase i).erase j
  have hi' : i ∈ S.erase j := mem_erase.mpr ⟨ne,hi⟩
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  have hti : i ∉ T := fun e => (not_mem_erase i S) (mem_of_mem_erase e)
  have htj : j ∉ T := not_mem_erase _ _
  have lt : T.card < m :=
    (card_erase_lt_of_mem hj').trans_le (card_erase_le.trans hs)
  have ai : insert i T = S.erase j := by
    unfold T
    rw [erase_right_comm, insert_erase hi']
  have aj : insert j T = S.erase i := insert_erase hj'
  have e := h.swap_product lt hti j
  have f := h.swap_product lt htj i
  rw [ai] at e
  rw [aj,ip_comm (pr a T (a i))] at f
  constructor
  · apply le_of_mul_le_mul_left _ (h.proj_pos lt hti)
    exact e.le.trans (sub_le_self _ (sq_nonneg _))
  · unfold rowDistSq
    rw [show (S.erase j).erase i = T from erase_right_comm]
    rw [mul_comm _ (sq (pr a T (a j))), f,
        mul_comm (sq (pr a (S.erase j) (a j))), e,
        mul_comm (sq (pr a T (a j)))]

/-- Large restoration requires a small initial pivot or a large lifted length. -/
theorem Stable.restore_pivot (h : Stable a t) (hs : S.card ≤ m)
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    {b c d : ℝ} (small : rowDistSq a S j ≤ b)
    (large : c ≤ rowDistSq a (S.erase i) j)
    (cap : rowDistSq a (S.erase j) i ≤ d) :
    rowDistSq a S i * c ≤ b * d := by
  have pos : ∀ (U : Sites n) (k : Fin n), 0 ≤ rowDistSq a U k := by
    intro U k
    exact sq_ge _
  calc
    _ ≤ rowDistSq a S i * rowDistSq a (S.erase i) j :=
        mul_le_mul_of_nonneg_left large (pos _ _)
    _ = _ := (h.distance_deletion hs hi hj ne).2
    _ ≤ _ := mul_le_mul small cap (pos _ _) ((pos _ _).trans small)

/-- Among the retained labels, each restoration consumes one increase
in the count above the upper squared-distance threshold. -/
theorem Stable.count_restored (h : Stable a t) (hs : S.card ≤ m) (hi : i ∈ S)
    {b c : ℝ} (gap : b < c) :
    ((S.erase i).filter (fun j => rowDistSq a S j ≤ b ∧
      c ≤ rowDistSq a (S.erase i) j)).card +
      ((S.erase i).filter (fun j => c ≤ rowDistSq a S j)).card ≤
      ((S.erase i).filter (fun j => c ≤ rowDistSq a (S.erase i) j)).card := by
  let R := (S.erase i).filter (fun j => rowDistSq a S j ≤ b ∧
                              c ≤ rowDistSq a (S.erase i) j)
  let P := (S.erase i).filter (fun j => c ≤ rowDistSq a S j)
  have dis : Disjoint R P := by
    apply Finset.disjoint_left.mpr
    intro j hr hp
    exact (not_le_of_gt gap) ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.1)
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro j hj
  rcases mem_union.mp hj with hR | hP
  · exact mem_filter.mpr ⟨(mem_filter.mp hR).1, (mem_filter.mp hR).2.2⟩
  · obtain ⟨hji, old⟩ := mem_filter.mp hP
    obtain ⟨ne, hjS⟩ := mem_erase.mp hji
    exact mem_filter.mpr ⟨hji, old.trans (h.distance_deletion hs hi hjS ne.symm).1⟩

#print axioms CriticalFrames.Geometry.Stable.distance_deletion
#print axioms CriticalFrames.Geometry.Stable.restore_pivot
#print axioms CriticalFrames.Geometry.Stable.count_restored
end CriticalFrames.Geometry
end
