import StairPenalty
import StairFour
import StairVolume

/-! Examples at the original geometric types. At fixed l, the
guillotine requirement loses two tiles in the first example, and
ten in the second. The former has seventeen as its exact grid count. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Fifteen Progression

theorem example_195 :
    Minimum 195 93 13 16 26 60 17 ∧
    (∀ k, RealSplit 195 93 13 16 k 60 ↔ k≤26) ∧
    (∀ k, Guillotine 195 93 13 16 k 60 ↔ k≤24) ∧
    (∀ n, RealPacks 195 93 13 16 n ↔ n≤87) := by
  obtain ⟨_,real,cut,layout,count⟩ := penalty 2 (by decide)
  refine ⟨layout,real,?_,count⟩
  intro k
  exact (cut k).trans (by change k+2≤26 ↔ k≤24; omega)

theorem example_51051 :
    Minimum 51051 5093 221 232 450 4620 65 ∧
    (∀ k, RealSplit 51051 5093 221 232 k 4620 ↔ k≤450) ∧
    (∀ k, Guillotine 51051 5093 221 232 k 4620 ↔ k≤440) ∧
    (∀ n, RealPacks 51051 5093 221 232 n ↔ n≤5071) := by
  obtain ⟨_,real,cut,layout,count⟩ := penalty 10 (by decide)
  refine ⟨layout,real,?_,count⟩
  intro k
  exact (cut k).trans (by change k+10≤450 ↔ k≤440; omega)

/-- For the same pallet, the two projections together accept
some impossible splits, and full cuts exclude a different set. -/
theorem example_counts :
    (∑ e ∈ Finset.range 5, ∑ r ∈ Finset.range 5, (errors 5 3 2 e r).card)=5 ∧
    (∑ e ∈ Finset.range 5, ∑ r ∈ Finset.range 5, (forced 5 3 2 e r).card)=11 := by
  have p : Scale (4+1) 3 := ⟨by decide,by decide⟩
  have a := error_count p (by decide : 2<3)
  have b := forced_count p (by decide : 2<3)
  refine ⟨a,?_⟩
  change (∑ e ∈ Finset.range 5, ∑ r ∈ Finset.range 5, (forced 5 3 2 e r).card)+1+0=12 at b
  omega

#print axioms example_195
#print axioms example_51051
#print axioms example_counts
end PalletLoading.Support.Sampling.Profile.Stairs
