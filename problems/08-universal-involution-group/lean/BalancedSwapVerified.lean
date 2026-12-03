import RankThreeMarkCorrection
import BalancedRelative

namespace UniversalInvolutionGroup.BalancedSwapVerified

open CayleyRelators RankThreeMarkCorrection

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The four-input balanced word, with the fourth mark used twice. -/
def W (M : Model 4 A) (x z : A) : A :=
  M.groupLaws.comm (M.groupLaws.comm (M.groupLaws.comm x (M.gen 3)) z) (M.gen 3)

def Y : Universal 4 := value (inclusionModel 3) yWord
def K : Universal 4 := value (inclusionModel 3) kWord
def v : Universal 4 := W (canonical 4) Y (gen 0)
def w : Universal 4 := (canonical 4).groupLaws.comm
  ((canonical 4).groupLaws.comm ((canonical 4).groupLaws.comm v (gen 2)) (gen 1)) (gen 2)
def z : Universal 4 := (canonical 4).groupLaws.comm
  ((canonical 4).groupLaws.comm ((canonical 4).groupLaws.comm v (gen 1)) (gen 2)) (gen 1)

/-- The fixed word is the genuine marked commutator [a,b,c,d,a,d]. -/
theorem v_eq_marked : v =
    (canonical 4).groupLaws.comm
      ((canonical 4).groupLaws.comm
        ((canonical 4).groupLaws.comm
          ((canonical 4).groupLaws.comm
            ((canonical 4).groupLaws.comm (gen 0) (gen 1)) (gen 2)) (gen 3))
        (gen 0)) (gen 3) := by
  unfold v Y W
  rw [value_yWord]
  rfl

theorem correctedSwap_comm (x y : Universal 4) :
    correctedSwap ((canonical 4).groupLaws.comm x y) =
      (canonical 4).groupLaws.comm (correctedSwap x) (correctedSwap y) := by
  simp only [GroupLaws.comm, Model.groupLaws, canonical, correctedSwap_mul, correctedSwap_inv]

theorem correctedSwap_Y : correctedSwap Y = mul Y K := by
  have hy : mul Y Y = one :=
    Witness.square_one (inclusionModel 3) (.comm (.comm (.mark 0) (.mark 1)) (.mark 2))
  calc
    correctedSwap Y = value (inclusionModel 3) yPrimeWord := by
      exact (correctedSwap_value yWord).trans (transform_y (inclusionModel 3))
    _ = mul Y K := by
      unfold K kWord
      rw [value_append]
      change _ = mul Y (mul Y (value (inclusionModel 3) yPrimeWord))
      have hassoc : mul Y (mul Y (value (inclusionModel 3) yPrimeWord)) =
          mul (mul Y Y) (value (inclusionModel 3) yPrimeWord) :=
        by simpa only [canonical] using
          ((canonical 4).assoc Y Y (value (inclusionModel 3) yPrimeWord)).symm
      rw [hassoc, hy]
      exact ((canonical 4).oneMul _).symm

private def balancedModel : Model 4 (Universal 4) :=
  (canonical 4).rename (fun i => if i = 0 then K else if i = 1 then Y
    else if i = 2 then gen 0 else gen 3) (by
    intro i
    change square mul (if i = 0 then K else if i = 1 then Y
      else if i = 2 then gen 0 else gen 3) = one
    split
    · exact k_square_one (inclusionModel 3)
    · split
      · exact Witness.square_one (inclusionModel 3) (.comm (.comm (.mark 0) (.mark 1)) (.mark 2))
      · split
        · exact (canonical 4).genSq 0
        · exact (canonical 4).genSq 3)

theorem correctedSwap_v : correctedSwap v = v := by
  have hky : balancedModel.groupLaws.Commutes (balancedModel.gen 0) (balancedModel.gen 1) :=
    (y_commutes_k (inclusionModel 3)).symm
  have hka : balancedModel.groupLaws.Commutes (balancedModel.gen 0) (balancedModel.gen 2) :=
    (mark_commutes_k (inclusionModel 3)).symm
  have hb := BalancedRelative.balanced balancedModel hky hka
  change W (canonical 4) (mul Y K) (mul (gen 0) K) = v at hb
  have ha : value (inclusionModel 3) correctedWord = mul (gen 0) K := by
    change value (inclusionModel 3) ([0] ++ kWord) = _
    rw [value_append, value_mark]
    rfl
  have hd : correctedSwap ((canonical 4).gen 3) = (canonical 4).gen 3 := by
    change correctedSwap (gen 3) = gen 3
    simp [correctedSwap_gen]
  simpa [v, W, hd, correctedSwap_comm, correctedSwap_Y, correctedSwap_gen, ha] using hb

theorem correctedSwap_w : correctedSwap w = z := by
  simp only [w, z, correctedSwap_comm, correctedSwap_v, correctedSwap_gen]
  rfl

theorem correctedSwap_z : correctedSwap z = w := by
  simp only [w, z, correctedSwap_comm, correctedSwap_v, correctedSwap_gen]
  rfl

/-- The two actual obstruction words vanish together. -/
theorem w_eq_one_iff_z_eq_one : w = one ↔ z = one := by
  constructor
  · intro h
    calc
      z = correctedSwap w := correctedSwap_w.symm
      _ = one := by rw [h, correctedSwap_one]
  · intro h
    calc
      w = correctedSwap z := correctedSwap_z.symm
      _ = one := by rw [h, correctedSwap_one]

end UniversalInvolutionGroup.BalancedSwapVerified
