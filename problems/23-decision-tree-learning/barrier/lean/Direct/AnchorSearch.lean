import Direct.AnchorRetry

/-! Nonanticipating search on the anchor child first, with fresh probes. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
variable {I : Type} [DecidableEq I]

def attempt (i : I) (l r : DT I) : DT I :=
  retry (.ask i (.leaf false) r) l

def search (a : Input I) : DT I → ℕ → DT I
  | .leaf b, d => .leaf (b && decide (d = 0))
  | .ask i u v, d =>
    if a i then attempt i (search a v (d-1)) (search a u d)
    else attempt i (search a u (d-1)) (search a v d)

omit [DecidableEq I] in
theorem search_rule (a : Input I) (i : I) (l r : DT I) (d : ℕ) :
    search a (orient i (a i) l r) d =
      attempt i (search a l (d-1)) (search a r d) := by
  cases e : a i <;> simp [orient,search,e]

theorem attempt_space (i : I) (l r : DT I) :
    footprint (attempt i l r) ⊆ insert i (footprint l ∪ footprint r) := by
  apply (retry_scope l _).trans
  intro j h
  simp [footprint] at h ⊢
  tauto

theorem search_space (t : DT I) (a : Input I) (d : ℕ) :
    footprint (search a t d) ⊆ footprint t := by
  induction t generalizing d with
  | leaf b => simp [search,footprint]
  | ask i l r hl hr =>
    rw [search,footprint]
    split
    · apply (attempt_space _ _ _).trans
      exact insert_subset_insert i (union_subset ((hr (d-1)).trans subset_union_right)
        ((hl d).trans subset_union_left))
    apply (attempt_space _ _ _).trans
    exact insert_subset_insert i (union_subset ((hl _).trans subset_union_left)
      ((hr _).trans subset_union_right))

theorem attempt_fresh {i : I} {l r : DT I} (fl : fresh l) (fr : fresh r)
    (il : i ∉ footprint l) (ir : i ∉ footprint r)
    (dis : Disjoint (footprint l) (footprint r)) : fresh (attempt i l r) := by
  apply retry_fresh fl
  · simp [fresh,footprint,ir,fr]
  simp [footprint,il,dis]

theorem search_fresh (t : DT I) (a : Input I) (d : ℕ) (h : privateBits t) :
    fresh (search a t d) := by
  induction t generalizing d with
  | leaf b => simp [search,fresh]
  | ask i l r hl hr =>
    rw [privateBits] at h
    obtain ⟨il,ir,dis,pl,pr⟩ := h
    have nonl (j) : i ∉ footprint (search a l j) := fun he => il (search_space _ _ _ he)
    have nonr (j) : i ∉ footprint (search a r j) := fun he => ir (search_space _ _ _ he)
    rw [search]
    split
    · exact attempt_fresh (hr _ pr) (hl _ pl) (nonr _) (nonl _)
        (dis.symm.mono (search_space _ _ _) (search_space _ _ _))
    exact attempt_fresh (hl _ pl) (hr _ pr) (nonl _) (nonr _)
      (dis.mono (search_space _ _ _) (search_space _ _ _))

end Hunt

end Direct.Anchor
