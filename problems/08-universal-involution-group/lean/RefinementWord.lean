import TripleIdentities

/-!
The additional rank-three word used in the numerical upper presentation.
Its square follows from the elementary orbit of z under ⟨[x,y],y⟩.
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

/-- The exact digit string 12123121323. -/
def refinementWord (x y z : A) := x*y*x*y*z*x*y*x*z*y*z

theorem refinement_identity {x y : A} (hx : square G.mul x = G.one)
    (hy : square G.mul y = G.one) (hp : square G.mul (G.comm x y) = G.one) (z : A) :
    G.refinementWord x y z = G.conj z (G.comm x y) * G.conj z y * z := by
  have hc : G.comm x y = (x*y*x)*y := by
    unfold comm
    rw [G.inverse_unique (x := x) (y := x) hx, G.inverse_unique (x := y) (y := y) hy]
    simp only [G.assoc]
  have he : G.comm x y * y = x*y*x := by
    rw [hc, G.assoc (x*y*x), show y*y = G.one from hy, G.mulOne]
  unfold refinementWord conj
  rw [G.inverse_unique (x := G.comm x y) (y := G.comm x y) hp,
    G.inverse_unique (x := y) (y := y) hy]
  simp only [G.assoc]
  rw [← G.assoc (G.comm x y) y, he, hc]
  simp only [G.assoc]

end UniversalInvolutionGroup.GroupLaws

namespace UniversalInvolutionGroup.Model

variable (M : Model n A)

theorem refinement_square {x y z : A} (hx : square M.mul x = M.one)
    (hy : square M.mul y = M.one) (hz : square M.mul z = M.one) :
    square M.mul (M.groupLaws.refinementWord x y z) = M.one := by
  have hp := M.comm_square_mem hx hy
  obtain ⟨E, he, ep, ey⟩ := M.groupLaws.two_elem hp hy (M.sq_comm_right hx hy).symm
  have hb := M.elementary_orbit he hz
  have h := M.groupLaws.orbit_self he z
  rw [M.groupLaws.refinement_identity hx hy hp z]
  exact hb.sq (hb.mul (M.groupLaws.orbit_stable he h ep)
    (hb.mul (M.groupLaws.orbit_stable he h ey) h))

/-- Every marking substitution in the final refinement is valid in the
    ordinary group, without any assumption on its order. -/
theorem refinement_relation {x y z d : A} (hx : square M.mul x = M.one)
    (hy : square M.mul y = M.one) (hz : square M.mul z = M.one)
    (hd : square M.mul d = M.one) :
    fourth M.mul (M.mul (M.groupLaws.refinementWord x y (M.groupLaws.conj z d)) d) = M.one :=
  M.pair _ _ (M.refinement_square hx hy (M.groupLaws.conj_square_one hz d)) hd

end UniversalInvolutionGroup.Model
