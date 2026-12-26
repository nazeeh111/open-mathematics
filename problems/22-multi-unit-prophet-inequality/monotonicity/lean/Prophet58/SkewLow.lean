import Prophet58.SkewCharge

/-! Generated from the normalized polynomial. The integer checks
are reduced in the kernel. -/
namespace Prophet58.Skew
open Set
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000

def lowTable : List Cube.Term :=
  [ ⟨11466, 0, 0, 0⟩,
    ⟨4410, 0, 1, 0⟩,
    ⟨-9800, 0, 1, 1⟩,
    ⟨-2695, 0, 1, 2⟩,
    ⟨12642, 1, 0, 0⟩,
    ⟨-17542, 1, 0, 2⟩,
    ⟨-12348, 1, 1, 0⟩,
    ⟨-49000, 1, 1, 1⟩,
    ⟨49000, 1, 1, 2⟩,
    ⟨-26965, 1, 1, 3⟩,
    ⟨12348, 1, 2, 0⟩,
    ⟨19600, 1, 2, 1⟩,
    ⟨8085, 1, 2, 2⟩,
    ⟨25484, 2, 1, 3⟩,
    ⟨-17542, 2, 1, 4⟩,
    ⟨9600, 2, 1, 5⟩,
    ⟨-23765, 2, 2, 2⟩,
    ⟨31850, 2, 2, 3⟩,
    ⟨18880, 2, 2, 4⟩,
    ⟨-19600, 2, 3, 1⟩,
    ⟨-8085, 2, 3, 2⟩,
    ⟨19200, 3, 2, 4⟩,
    ⟨-19200, 3, 2, 5⟩ ]

theorem low_test : Cube.ok 3 5 7 lowTable = true := by decide +kernel

theorem low_charge {v w g : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) :
    charge (v*w) v g v+(v-(v*w))*penalty (v*w) ≤ v*gain v := by
  have e : 294000*(v*gain v-(charge (v*w) v g v+(v-(v*w))*penalty (v*w))) =
      v*Cube.eval v w g lowTable := by
    simp only [lowTable,Cube.eval,charge,yCoef,zCoef,gain,penalty,Int.cast_ofNat,Int.cast_neg]
    ring
  have nn := mul_nonneg hv.1 (Cube.sound low_test hv hw hg)
  rw [← e] at nn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nn (by norm_num))

end
end Prophet58.Skew
