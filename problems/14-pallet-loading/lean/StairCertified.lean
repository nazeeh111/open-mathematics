import StairBuild
import StairFrontier
import StairTotal

/-! Exact minimum, with arbitrary real grid origins, and sharp
horizontal frontier at each of the special vertical totals. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open AxisChange Fifteen Progression

variable {d g q e n : ℕ}

theorem Parameters.minimum (p : Parameters d g q e) (fit : e≤q) :
    Minimum (width d g) (board d g) (short d g) (long d g)
      (horizontal d g q e) (vertical d q e) (3*d+2) :=
  ⟨grids_iff.mpr (Blueprint.layout p fit),p.lower⟩

theorem Parameters.attainable (p : Parameters d g q e) :
    RealSplit (width d g) (board d g) (short d g) (long d g)
      (horizontal d g q e) (vertical d q e) ↔ e≤q :=
  ⟨fun f => (p.frontier f).2 rfl,fun fit => (p.minimum fit).1.sound⟩

theorem Parameters.optimum (p : Parameters d g q e) (n : ℕ) :
    RealPacks (width d g) (board d g) (short d g) (long d g) n ↔
      n≤horizontal d g q e+vertical d q e+(g-q) := by
  rw [p.toScale.optimum,p.gap]

theorem staircase (hd : 3≤d) (hq : q<g) (he : 0<e) (step : e≤d-2) (fit : e≤q) :
    let a := (d-1)*g+1
    let b := d*g+1
    let W := d*g*a
    let H := d*b+a
    let l := d^2*q+d*e
    let k := (d+2)*(d-1)*g-(d^2-1)*q-d*e
    Minimum W H a b k l (3*d+2) ∧
    (∀ K, RealSplit W H a b K l → K≤k) ∧
    (∀ n, RealPacks W H a b n ↔ n≤k+l+(g-q)) := by
  have p : Parameters d g q e := ⟨⟨hd,by omega⟩,he,by omega,hq⟩
  dsimp only
  rw [← p.count.1,← p.count.2]
  exact ⟨p.minimum fit,fun _ h => (p.frontier h).1,p.optimum⟩

theorem first_eleven :
    Minimum 30 26 5 7 9 12 11 ∧ (∀ n, RealPacks 30 26 5 7 n ↔ n≤22) := by
  have p : Parameters 3 2 1 1 := ⟨⟨by decide,by decide⟩,by decide,by decide,by decide⟩
  exact ⟨p.minimum le_rfl,p.optimum⟩

#print axioms Parameters.minimum
#print axioms Parameters.attainable
#print axioms Parameters.optimum
#print axioms staircase
#print axioms first_eleven
end PalletLoading.Support.Sampling.Profile.Stairs
