import Prophet58.SkewCharge

/-! Generated from the normalized polynomial. The integer checks
are reduced in the kernel. -/
namespace Prophet58.Skew
open Set
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000

def highTable : List Cube.Term :=
  [ ⟨15876, 0, 0, 0⟩,
    ⟨-9800, 0, 0, 1⟩,
    ⟨-2695, 0, 0, 2⟩,
    ⟨19600, 1, 0, 1⟩,
    ⟨8085, 1, 0, 2⟩,
    ⟨12642, 1, 1, 0⟩,
    ⟨-49000, 1, 1, 1⟩,
    ⟨33320, 1, 1, 2⟩,
    ⟨-26965, 1, 1, 3⟩,
    ⟨-1862, 1, 2, 2⟩,
    ⟨-19600, 2, 0, 1⟩,
    ⟨-8085, 2, 0, 2⟩,
    ⟨-23765, 2, 1, 2⟩,
    ⟨63210, 2, 1, 3⟩,
    ⟨3200, 2, 1, 4⟩,
    ⟨-5876, 2, 2, 3⟩,
    ⟨-1862, 2, 2, 4⟩,
    ⟨9600, 2, 2, 5⟩,
    ⟨19200, 3, 2, 4⟩,
    ⟨-19200, 3, 2, 5⟩ ]

theorem high_test : Cube.ok 3 2 7 highTable = true := by decide +kernel

theorem high_charge {v w g : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) :
    charge v (v*w) g v+(v-v)*penalty v ≤ v*gain (v*w) := by
  have e : 294000*(v*gain (v*w)-(charge v (v*w) g v+(v-v)*penalty v)) =
      v*Cube.eval v w g highTable := by
    simp only [highTable,Cube.eval,charge,yCoef,zCoef,gain,penalty,Int.cast_ofNat,Int.cast_neg]
    ring
  have nn := mul_nonneg hv.1 (Cube.sound high_test hv hw hg)
  rw [← e] at nn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nn (by norm_num))

end
end Prophet58.Skew
