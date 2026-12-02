import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Image

/-!
# The occupied long-side set in a finite unbalanced stable marriage market

A matching is an embedding of the short side into the long side. A short-side
agent strictly prefers smaller ranks. A matching is stable exactly when
every long-side agent whom someone strictly prefers to their assigned partner
is occupied by someone that agent strictly prefers to the challenger.
-/

namespace IrvingLeather.QuadrantPartners

variable {M W : Type*}

def Stable (rm : M → W → ℕ) (rw : W → M → ℕ) (f : M ↪ W) : Prop :=
  ∀ m w, rm m w < rm m (f m) → ∃ n, f n = w ∧ rw w n < rw w m

/-- Rank-injectivity on the short side and the two stability predicates suffice
to force equal sets of occupied long-side agents. -/
theorem samePartners [Fintype M] (rm : M → W → ℕ) (rw : W → M → ℕ)
    (strict : ∀ m, Function.Injective (rm m)) (e f : M ↪ W)
    (he : Stable rm rw e) (hf : Stable rm rw f) : Set.range e = Set.range f := by
  classical
  suffices incl : ∀ (g h : M ↪ W), Stable rm rw g → Stable rm rw h → Set.range h ⊆ Set.range g by
    exact Set.Subset.antisymm (incl f e hf he) (incl e f he hf)
  intro g h hg hh
  let s := Finset.univ.filter fun m => rm m (g m) < rm m (h m)
  have mem (m : M) : m ∈ s ↔ rm m (g m) < rm m (h m) := by simp [s]
  have closed : s.map g ⊆ s.map h := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨n, hn, hr⟩ := hh m (g m) ((mem m).mp hm)
    refine Finset.mem_map.mpr ⟨n, (mem n).mpr ?_, hn⟩
    by_contra! hge
    rcases hge.lt_or_eq with hlt | heq
    · obtain ⟨l, hl, hlr⟩ := hg n (h n) hlt
      have lm : l = m := g.injective (hl.trans hn)
      subst l
      rw [hn] at hlr
      exact (lt_asymm hr hlr)
    · have hnm : n = m := g.injective ((strict n heq).symm.trans hn)
      subst n
      exact (lt_irrefl _ hr)
  have same : s.map g = s.map h := Finset.eq_of_subset_of_card_le closed (by simp)
  rintro w ⟨m, rfl⟩
  by_cases inS : m ∈ s
  · have hw : h m ∈ s.map g := by
      rw [same]
      exact Finset.mem_map.mpr ⟨m, inS, rfl⟩
    obtain ⟨n, _, hn⟩ := Finset.mem_map.mp hw
    exact ⟨n, hn⟩
  · have hle : rm m (h m) ≤ rm m (g m) := le_of_not_gt (fun t => inS ((mem m).mpr t))
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨n, hn, _⟩ := hg m (h m) hlt
      exact ⟨n, hn⟩
    · exact ⟨m, (strict m heq).symm⟩

#print axioms samePartners

end IrvingLeather.QuadrantPartners
