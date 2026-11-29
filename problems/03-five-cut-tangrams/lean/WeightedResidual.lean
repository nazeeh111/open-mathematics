import LocalCheck

namespace Tangrams.WeightedResidual
open Upper

def weightSum (weights : Nat → Int) (positions : List Nat) : Int :=
  (positions.map weights).sum

def check (word : Nat → Nat) (length : Nat) (weights : Nat → Int) (D : Nat) : Bool :=
  (fastCandidates word 0 length).all (fun t => decide
    (t.first + t.size ≤ t.second → weightSum weights t.positions ≤ (D : Int))) &&
  decide (5 * (D : Int) < weightSum weights (List.range length))

private theorem twin_disjoint (tile : Twin) (pos : 0 < tile.size)
    (order : tile.first < tile.second) (nodup : tile.positions.Nodup) :
    tile.first + tile.size ≤ tile.second := by
  refine Classical.byContradiction (fun h => ?_)
  have offset : tile.second - tile.first < tile.size := by omega
  have left : tile.second ∈ (List.range tile.size).map (tile.first + ·) := by
    refine List.mem_map.mpr ⟨tile.second - tile.first, List.mem_range.mpr offset, ?_⟩
    omega
  have right : tile.second ∈ (List.range tile.size).map (tile.second + ·) := by
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr pos, by simp⟩
  unfold Twin.positions at nodup
  exact (List.pairwise_append.mp nodup).2.2 _ left _ right rfl

private theorem sum_append (a b : List Int) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; omega

private theorem sum_perm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.sum_cons]; omega
  | swap x y xs => simp only [List.sum_cons]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

private theorem total_bound (weights : Nat → Int) (D : Nat) (tiles : List Twin)
    (bounded : ∀ t ∈ tiles, weightSum weights t.positions ≤ (D : Int)) :
    weightSum weights (tiles.flatMap Twin.positions) ≤ (tiles.length : Int) * (D : Int) := by
  induction tiles with
  | nil => simp [weightSum]
  | cons t ts ih =>
    have hb := bounded t (by simp)
    have hi := ih (fun u hu => bounded u (by simp [hu]))
    simp only [List.flatMap_cons, weightSum, List.map_append, sum_append] at *
    simp only [List.length_cons, Int.ofNat_add, Int.ofNat_one, Int.add_mul, Int.one_mul]
    omega

theorem check_reject {word : Nat → Nat} {length : Nat} {weights : Nat → Int} {D : Nat}
    (h : check word length weights D = true) : ¬ PairedFactor word 0 length := by
  obtain ⟨bounded, heavy⟩ := Bool.and_eq_true_iff.mp h
  have heavy := of_decide_eq_true heavy
  rintro ⟨tiles, budget, coverage, valid⟩
  have bound : ∀ t ∈ tiles, weightSum weights t.positions ≤ (D : Int) := by
    intro t ht
    obtain ⟨positive, order, inside, equal⟩ := valid t ht
    have available := fastCandidates_complete word 0 length t positive order inside equal
    have hb := of_decide_eq_true (List.all_eq_true.mp bounded t available)
    have nd := coverage.nodup_iff.mpr List.nodup_range
    exact hb (twin_disjoint t positive order ((List.pairwise_flatMap.mp nd).1 t ht))
  have sumBound := total_bound weights D tiles bound
  have sumEq : weightSum weights (tiles.flatMap Twin.positions) =
      weightSum weights (List.range length) := sum_perm (coverage.map weights)
  have countBound : (tiles.length : Int) ≤ 5 := by omega
  have productBound := Int.mul_le_mul_of_nonneg_right countBound (Int.ofNat_zero_le D)
  omega

#print axioms check_reject
end Tangrams.WeightedResidual
