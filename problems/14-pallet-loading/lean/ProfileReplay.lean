import ProfileVerify
import ProfileLoss

/-! Independent checks of short profile certificates. The first two
examples require the second query. The large example places an
accepted split next to an impossible split that passes both tables. -/

namespace PalletLoading.Support.Sampling.Profile.Packet
open Progression

private def plusSecond : Witness := ⟨(4,0),(0,5),(0,0),1,2,0⟩
private def minusSecond : Witness := ⟨(3,0),(0,5),(0,0),3,1,0⟩

theorem both_second :
    verify 16 20 4 5 10 4 true plusSecond=true ∧
    verify 28 21 4 7 5 14 true minusSecond=true ∧
    (∀ w, verify 16 20 4 5 10 4 false w=false) ∧
    (∀ w, verify 28 21 4 7 5 14 false w=false) := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro w
    cases hit : verify 16 20 4 5 10 4 false w with
    | false => rfl
    | true =>
      rw [verify,Bool.and_eq_true] at hit
      have works : (lower 20 5 3 1 4 1).works 4 5 3 10 :=
        (Request.accept_iff (by decide) (by decide)).mp ⟨w,hit.2⟩
      have plan : Supply 20 4 5 3 1 10 4 1 :=
        (supply_hull (by decide) (by decide) (by decide) (by decide)).mpr (lower_iff.mp works)
      exact False.elim (second_needed.2.2.1 plan)
  · intro w
    cases hit : verify 28 21 4 7 5 14 false w with
    | false => rfl
    | true =>
      rw [verify,Bool.and_eq_true] at hit
      have works : (upper 21 7 2 14 2).works 4 7 4 5 :=
        (Request.accept_iff (by decide) (by decide)).mp ⟨w,hit.2⟩
      have plan : Capped 21 4 7 4 2 5 14 2 :=
        (capped_hull (by decide) (by decide) (by decide) (by decide)).mpr (upper_iff.mp works)
      exact False.elim (second_cap_needed.2.2.1 plan)

theorem all_modes :
    verify 152 2927 8 50 49 974 false ⟨(1,19),(2,9),(1,21),1,1,1⟩=true ∧
    verify 770 13640 22 154 59 1333 false ⟨(38,14),(39,2),(38,15),3,1,1⟩=true ∧
    verify 1302 2785 62 118 55 327 false ⟨(15,2),(15,1),(16,7),2,2,7⟩=true ∧
    verify 1302 2785 62 118 55 327 true ⟨(16,4),(16,5),(15,7),2,8,1⟩=true := by decide

theorem mutated :
    verify 16 20 4 5 10 4 true ⟨(4,0),(0,5),(0,0),1,1,0⟩=false ∧
    verify 28 21 4 7 5 14 true ⟨(3,0),(0,4),(0,0),3,1,0⟩=false ∧
    guard 5 2 3=false ∧ guard 43 7 10=false := by decide

/-- Failure of the board guard only says this verifier does not cover
the parameters. Here the two counts are divisible and six grids suffice. -/
theorem outside :
    guard 43 7 10=false ∧ RealSplit 43 59 7 10 8 24 := by
  have w : Width 43 7 10 2 2 3 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    intro i j fit
    omega
  have va : Three.Valid 59 7 10 59 (4,2) := by unfold Three.Valid; decide
  have mix : Three.Mix 59 7 10 59 2 8 4 1 := ⟨_,_,_,2,0,0,va,va,va,rfl,rfl,rfl⟩
  exact ⟨by decide,(w.six mix.hull).sound⟩

private def large (u : ℕ) : Witness := ⟨(1,4*u+1),(0,4*u+2),(0,0),1,1,0⟩

theorem large_check :
    let u := 2^219
    verify 9 (12*(2*u+1)) 3 4 (8*u+3) (9*u+4) false (large u)=true := by decide

theorem adjacent (u : ℕ) :
    RealSplit 9 (12*(2*u+1)) 3 4 (8*u+3) (9*u+4) ∧
    Nine.Sampled (2*u+1) (8*u+4) (9*u+4) ∧
    ¬RealSplit 9 (12*(2*u+1)) 3 4 (8*u+4) (9*u+4) := by
  rw [Nine.feasible,Nine.gap]
  refine ⟨⟨3*u+1,3*u+2,?_⟩,?_⟩
  · unfold Nine.Fit
    omega
  · unfold Nine.Miss
    omega

#print axioms both_second
#print axioms all_modes
#print axioms mutated
#print axioms outside
#print axioms large_check
#print axioms adjacent
end PalletLoading.Support.Sampling.Profile.Packet
