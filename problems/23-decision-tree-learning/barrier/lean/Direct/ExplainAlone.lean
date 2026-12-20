import Direct.ExplainClear

/-! Forcing a single active term in every completion. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Table

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {U : Table I E}
variable {t : ℕ} {S : Finset I}

def active (U : Table I E) (X : Finset I) := univ.filter fun e => U.holds e X

def parity (U : Table I E) (X : Finset I) : Bool :=
  decide ((U.active X).card % 2 = 1)

def fixed (U : Table I E) (S : Finset I) (b : Bool) :=
  univ.filter fun X : Finset I => ∀ Y : Finset I, (∀ i ∉ S, (i ∈ X ↔ i ∈ Y)) → U.parity Y = b

def alone (U : Table I E) (S : Finset I) (e : E) :=
  univ.filter fun X : Finset I => ∀ Y : Finset I, (∀ i ∉ S, (i ∈ X ↔ i ∈ Y)) → U.active Y = {e}

theorem clear_false (U : Table I E) (S : Finset I) :
    U.clear S ⊆ U.fixed S false := by
  intro X hX
  refine mem_filter.mpr ⟨mem_univ _,fun Y hy => ?_⟩
  have no : U.active Y = ∅ := by
    ext j
    simp only [not_mem_empty,iff_false]
    intro hj
    apply mem_clear.mp hX j
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact (hy i b).trans ((mem_filter.mp hj).2 i a)
  simp [parity,no]

theorem alone_true (U : Table I E) (S : Finset I) (e : E) :
    U.alone S e ⊆ U.fixed S true := by
  intro X hx
  refine mem_filter.mpr ⟨mem_univ _,fun Y hy => ?_⟩
  have ha : U.active Y = {e} := (mem_filter.mp hx).2 Y hy
  simp [parity,ha]

theorem apart (U : Table I E) (S : Finset I) (e j : E) (ne : e ≠ j) :
    Disjoint (U.alone S e) (U.alone S j) := by
  apply disjoint_left.mpr
  intro X he hj
  have a : U.active X = {e} := (mem_filter.mp he).2 X (fun _ _ => Iff.rfl)
  have b : U.active X = {j} := (mem_filter.mp hj).2 X (fun _ _ => Iff.rfl)
  exact ne (by simpa using a.symm.trans b)

/-- Planting a missed term in a cleared assignment works even if some
pairs of terms can hold simultaneously. -/
theorem Thin.plant (h : U.Thin t) {e : E} (miss : e ∈ U.misses S)
    {X : Finset I} (hx : X ∈ U.clear S) :
    patch (U.B e) X (U.tag e) ∈ U.alone S e := by
  have dis : Disjoint (U.B e) S := (mem_filter.mp miss).2
  refine mem_filter.mpr ⟨mem_univ _,fun Y hy => ?_⟩
  have good : U.holds e Y := by
    intro i hi
    have free : i ∉ S := fun p => disjoint_left.mp dis hi p
    exact (hy i free).symm.trans (patch_here hi)
  ext j
  rw [mem_singleton]
  refine ⟨fun hj => ?_,fun eq => eq.symm ▸ (mem_filter.mpr ⟨mem_univ _,good⟩ : e ∈ U.active Y)⟩
  by_contra ne
  have rival : U.holds j Y := (mem_filter.mp hj).2
  have sep := h.compat j e ne Y rival good
  apply mem_clear.mp hx j
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  have off : i ∉ U.B e := fun p => disjoint_left.mp sep a p
  exact (patch_away off).symm.trans ((hy i b).trans (rival i a))

theorem Thin.one_term (h : U.Thin t) {e : E} (miss : e ∈ U.misses S) :
    (U.clear S).card ≤ (U.alone S e).card * 2^t := by
  rw [← h.width e]
  apply refill
  intro X hx
  exact ⟨_,h.plant miss hx,fun _ hi => (patch_away hi).symm⟩

end Table

end Direct.Explain
