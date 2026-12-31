import VisibleCuts

/-! Screen the full opposite family using just the bounding visible
boxes, and recover the degree, rank, both cuts and clipping budget. -/
namespace PalletLoading.ForcedCrossing
open Finset

variable {U : Type} [Fintype U] [DecidableEq U]
variable {r : Run} {qs : U → Run} {f : ℕ → U} {mark : Box → Prop}
variable {base : Span} {others : U → Span}

def screens (qs : U → Run) := fun u => screen (qs u) false

theorem indexed_decoder (h : Family r qs f mark)
    (er : ClippedEnds r true base)
    (eqs : ∀ u, ClippedEnds (qs u) false (others u))
    {d i w : ℕ} (preceding : U → Fin d) (inj : Function.Injective preceding)
    (slots : UnitSlots r w) (hi : r.inner i) :
    let R := screen r true
    let Q := screens qs
    let k := position R Q (f i)
    neighbors R Q = (Ico 1 r.last).image f ∧
    R.body.hi - R.body.lo = (neighbors R Q).card * w ∧
    k = i-1 ∧ r.cut i = R.body.lo + k*w ∧
    r.cut (i+1) = R.body.lo + (k+1)*w ∧ k+1 ≤ d := by
  obtain ⟨dir,width,gap⟩ := screen_fields h.row er
  have spans (u : U) : (screens qs u).body = (qs u).body :=
    (screen_fields (h.col u) (eqs u)).2.1
  have links : neighbors (screen r true) (screens qs) = neighbors r qs := by
    ext u
    have sign : (screens qs u).up = (qs u).up :=
      (screen_fields (h.col u) (eqs u)).1
    have face : (screens qs u).facing false = (qs u).facing false :=
      (screen_fields (h.col u) (eqs u)).2.2
    simp only [neighbors,mem_filter,mem_univ,true_and,Candidate,
      dir,width,gap,spans,sign,face]
  have same : position (screen r true) (screens qs) (f i) = position r qs (f i) := by
    simp only [position,links,dir,spans]
  obtain ⟨lower,upper,limit⟩ := edge_order_with_budget h preceding inj slots hi
  have length := (recover_from_neighbors h slots hi).1
  dsimp only
  rw [links,width,same]
  exact ⟨h.image_eq,length,h.rank_eq hi,lower,upper,limit⟩

#print axioms indexed_decoder
end PalletLoading.ForcedCrossing
