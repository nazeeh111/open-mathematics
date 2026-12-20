import NineGrids
import BarProgression

/-! Independent applications to the real-coordinate packing predicate.
Both directions concern arbitrary packings, including mixed orientations. -/
namespace PalletLoading.BandAcceptance
open Signed Bands Samples Grids Lines

/-- The example with 5769 tiles and all its extensions by a width period. -/
theorem strip_example (p n : ℕ) :
    RealPacks (4108*p+5134) 4617 4 1027 n ↔ n≤4617*p+5769 := by
  apply nine_exact (β:=3) (u:=1024) (v:=512) (D:=1) (F:=518) (L:=3080) (r:=2)
  all_goals first | decide | omega

theorem original_example (p n : ℕ) :
    RealPacks (11*(4108*p+5134)+3) (11*4617+7) 44 11297 n ↔ n≤4617*p+5769 := by
  rw [normalize_factor (by decide : 0<11) (by decide : 11 ∣ 44) (by decide : 11 ∣ 11297)]
  rw [show (11*(4108*p+5134)+3)/11=4108*p+5134 by omega]
  exact strip_example p n

private def wind : List Box :=
  [⟨0,0,4,3⟩,⟨4,0,3,4⟩,⟨3,4,4,3⟩,⟨0,3,3,4⟩]

private theorem start : RealPacks 7 7 4 3 4 := by
  have d : ∀ p ∈ wind, Aligned 4 3 p := by simp [wind,Aligned]
  have w : ∀ p ∈ wind, Within 7 7 p := by simp [wind,Within]
  have sep : wind.Pairwise Apart := by simp [wind,List.pairwise_cons,Apart]
  have h : Cert 7 7 4 3 4 (4*(4*3)) := list_cert _ d w sep
  exact h.sound (by decide) (by decide)

/-- The larger side can change places with the smaller one. -/
theorem square (k n : ℕ) :
    RealPacks (7+8*k) (7+8*k) 4 (3+4*k) n ↔ n≤4+4*k := by
  have s : Strict 3 7 7 2 2 1 := Or.inl (by exact ⟨rfl,rfl,rfl,by decide⟩)
  have e := repeat_step (by decide : 0<4) (by decide : 0<3) s
    (show 7*7=4*(4*3)+1 by decide) k
  have packing : RealPacks (7+8*k) (7+8*k) 4 (3+4*k) (4+4*k) := by
    simpa only [show 4*2=8 by rfl,show 2*2=4 by rfl,mul_comm k] using e.mp start
  refine ⟨?_,fun h => restrict packing h⟩
  intro pack
  have b := Regions.upper pack (by omega)
  by_contra! big
  have h := Nat.mul_le_mul_right (4*(3+4*k)) (show 5+4*k≤n by omega)
  nlinarith only [b,h,Nat.zero_le (bar (7+8*k) (7+8*k) (3+4*k)),Nat.zero_le k]

example : ¬ RealPacks 5134 4617 4 1027 5770 := by
  exact fun q => absurd ((strip_example 0 5770).mp q) (by decide)

#print axioms original_example
#print axioms square
end PalletLoading.BandAcceptance
