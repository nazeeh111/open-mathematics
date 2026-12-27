import ProjectionBase

/-! Spectral lower bounds survive contraction and erasure for Parseval arrays.
The map into the old row set records retained coordinates.  For each output
signal the certificate asks for an input giving these evaluations and
vanishing at the contracted rows. No inverse square root is needed. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset

variable {n m N M : ℕ}

def IsParseval (a : ArrayR n m) : Prop :=
  ∀ x : Vec m, (∑ i, ip (a i) x ^ 2) = sq x

structure RestrictsTo (a : ArrayR n m) (b : ArrayR N M)
    (u : Sites n) (e : Fin N ↪ Fin n) : Prop where
  separate : ∀ i, e i ∉ u
  dimension : u.card + M = m
  lift : ∀ y : Vec M, ∃ x : Vec m, Null a u x ∧
            ∀ i, ip (b i) y = ip (a (e i)) x

variable {a : ArrayR n m} {b : ArrayR N M} {t : ℝ}
    {u : Sites n} {e : Fin N ↪ Fin n}

/-- Parseval normalization on the reduced column space can only
shrink squared signal lengths in the lifted coordinates. -/
theorem IsParseval.restricted_length (ha : IsParseval a) (hb : IsParseval b)
    {x : Vec m} {y : Vec M}
    (hxy : ∀ i, ip (b i) y = ip (a (e i)) x) : sq y ≤ sq x := by
  rw [← hb, ← ha]
  calc
    _ = ∑ j ∈ (univ.map e), ip (a j) x ^ 2 := by
      rw [sum_map]
      exact sum_congr rfl (fun i _ => by rw [hxy i])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Any common squared lower bound on old square row restrictions
also holds in the reduced Parseval array. -/
theorem Stable.restrictsTo (h : Stable a t)
    (ha : IsParseval a) (hb : IsParseval b) (d : RestrictsTo a b u e) :
    Bound b t := by
  intro s hs y
  obtain ⟨x, zero, data⟩ := d.lift y
  have hdis : Disjoint u (s.map e) := by
    apply disjoint_left.mpr
    intro j hj hm
    obtain ⟨i, _, hije⟩ := mem_map.mp hm
    exact d.separate i (hije.symm ▸ hj)
  have hc : (u ∪ s.map e).card = m := by
    rw [card_union_of_disjoint hdis, card_map, hs, d.dimension]
  have small : (∑ i ∈ u, ip (a i) x ^ 2) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [zero j hj]
    norm_num
  calc
    _ ≤ t * sq x := mul_le_mul_of_nonneg_left (ha.restricted_length hb data) h.pos.le
    _ ≤ ∑ j ∈ u ∪ s.map e, ip (a j) x ^ 2 := h.bound _ hc x
    _ = _ := by
      rw [sum_union hdis,small,zero_add,sum_map]
      exact sum_congr rfl (fun i _ => by rw [data i])

#print axioms CriticalFrames.Geometry.IsParseval.restricted_length
#print axioms CriticalFrames.Geometry.Stable.restrictsTo
end CriticalFrames.Geometry
end
