import CommonRounds
import XorSplit
import Mathlib.Data.Finset.Card

/-!
# At most 268 for the order-eight XOR rankings

The argument starts with any complementary profile having the XOR
ranks for the men. It counts possible cuts rather than assignments.
-/
namespace IrvingLeather.XorSplit
open StableMarriage IrvingLeather.CommonRounds
set_option maxHeartbeats 600000

variable (p : Profile 8) (hc : complementary p)
variable (hx : ∀ i w, (p.manRank i w).val = (i.val ^^^ w.val) % 8)
include hx in
theorem partner (i w a : Person) (h : (i.val ^^^ w.val) % 8 = a.val) :
    (roundPerm p hc a).symm w = i := by
  apply (roundPerm p hc a).injective
  rw [Equiv.apply_symm_apply,round_apply]
  show w = (p.manRank i).symm a
  apply (p.manRank i).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext ((hx i w).trans h)

include hx in
theorem splitCut (v : Person → Person) (hv : closed p hc v) : coherent v := by
  have same (a b i j w : Person) (h : a.val+1=b.val)
      (hi : (i.val ^^^ w.val) % 8 = a.val) (hj : (j.val ^^^ w.val) % 8 = b.val) :
      b.val ≤ (v i).val ↔ b.val ≤ (v j).val := by
    have e := hv a b h w
    rw [partner p hc hx i w a hi,partner p hc hx j w b hj] at e
    exact e
  refine ⟨?_,?_,?_⟩
  · exact ⟨same 0 1 0 1 0 (by decide) (by decide) (by decide),
      same 0 1 2 3 2 (by decide) (by decide) (by decide),
      same 1 2 0 3 1 (by decide) (by decide) (by decide),
      same 1 2 1 2 0 (by decide) (by decide) (by decide),
      same 2 3 0 1 2 (by decide) (by decide) (by decide),
      same 2 3 2 3 0 (by decide) (by decide) (by decide),
      same 4 5 0 1 4 (by decide) (by decide) (by decide),
      same 4 5 2 3 6 (by decide) (by decide) (by decide),
      same 5 6 0 3 5 (by decide) (by decide) (by decide),
      same 5 6 1 2 4 (by decide) (by decide) (by decide),
      same 6 7 0 1 6 (by decide) (by decide) (by decide),
      same 6 7 2 3 4 (by decide) (by decide) (by decide)⟩
  · exact ⟨same 0 1 7 6 7 (by decide) (by decide) (by decide),
      same 0 1 5 4 5 (by decide) (by decide) (by decide),
      same 1 2 7 4 6 (by decide) (by decide) (by decide),
      same 1 2 6 5 7 (by decide) (by decide) (by decide),
      same 2 3 7 6 5 (by decide) (by decide) (by decide),
      same 2 3 5 4 7 (by decide) (by decide) (by decide),
      same 4 5 7 6 3 (by decide) (by decide) (by decide),
      same 4 5 5 4 1 (by decide) (by decide) (by decide),
      same 5 6 7 4 2 (by decide) (by decide) (by decide),
      same 5 6 6 5 3 (by decide) (by decide) (by decide),
      same 6 7 7 6 1 (by decide) (by decide) (by decide),
      same 6 7 5 4 3 (by decide) (by decide) (by decide)⟩
  · have cross (i j w : Person) (hi : (i.val ^^^ w.val) % 8 = 3)
        (hj : (j.val ^^^ w.val) % 8 = 4) : flag (v i) = flag (v j) := by
      have x : 4 ≤ (v i).val ↔ 4 ≤ (v j).val := same 3 4 i j w (by decide) hi hj
      unfold flag
      by_cases left : 4 ≤ (v i).val
      · simp [left,x.mp left]
      · have right : ¬4 ≤ (v j).val := fun h => left (x.mpr h)
        simp [left,right]
    simp only [bits,cross 0 7 3 (by decide) (by decide),
      cross 1 6 2 (by decide) (by decide),
      cross 2 5 1 (by decide) (by decide),
      cross 3 4 0 (by decide) (by decide)]

include hc hx in
theorem count_upper : numStableMatchings p ≤ 268 := by
  classical
  rw [common_count p hc]
  let F (x : {v : Person → Person // closed p hc v}) : ↥records.toFinset :=
    ⟨pack x.val,List.mem_toFinset.mpr (recorded (splitCut p hc hx x.val x.property))⟩
  have a : Function.Injective F := by
    intro u v e
    have e' : pack u.val = pack v.val := congrArg Subtype.val e
    exact Subtype.ext (inject (splitCut p hc hx u.val u.property)
      (splitCut p hc hx v.val v.property) e')
  calc
    _ ≤ Fintype.card ↥records.toFinset := Fintype.card_le_of_injective F a
    _ = records.toFinset.card := Fintype.card_coe _
    _ ≤ records.length := List.toFinset_card_le records
    _ = 268 := total

#print axioms splitCut
#print axioms count_upper
end IrvingLeather.XorSplit
