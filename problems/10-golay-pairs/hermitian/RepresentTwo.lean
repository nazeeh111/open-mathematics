import LineBasis

/-! Every unimodular rank-two Hermitian form representing the
constant 2 is the half-dot-product form on a reciprocal line lattice. -/
namespace GolayNeighbour
open GolayDivision GolayShort Finset
open scoped Pointwise
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section


structure Form where
  a : R
  b : R
  d : R
  ar : rev a = a
  dr : rev d = d
  unit : a*d-b*rev b=1

namespace Form

def inner (H : Form) (x y u v : R) : R :=
  rev x*(H.a*u + H.b*v) + rev y*(rev H.b*u + H.d*v)

def represents (H : Form) (r : R) := ∃ x y, H.inner x y x y = r

/-- A basis of the lattice on which the original form is half the
standard inner product. Each point has a unique preimage. -/
structure Chart (H : Form) (L : Line) (a b c d : R) : Prop where
  det : a*d - b*c = 2
  image : ∀ x y, L.lat x y ↔ ∃ u v, a*u+c*v=x ∧ b*u+d*v=y
  pairing : ∀ x y u v,
    rev (a*x+c*y)*(a*u+c*v) + rev (b*x+d*y)*(b*u+d*v) = 2*H.inner x y u v

variable {H : Form} {L : Line} {a b c d : R}

lemma Chart.injective (ch : H.Chart L a b c d) {x y u v : R}
    (eq : a*x+c*y=a*u+c*v) (eq' : b*x+d*y=b*u+d*v) : x=u ∧ y=v := by
  have t := ch.det
  have pos : a*d-b*c≠0 := by rw [t]; exact two_nonzero
  constructor
  · apply mul_left_cancel₀ pos
    calc
      _ = d*(a*x+c*y)-c*(b*x+d*y) := by ring
      _ = _ := by rw [eq,eq'];ring
  · apply mul_left_cancel₀ pos
    calc
      _ = a*(b*x+d*y)-b*(a*x+c*y) := by ring
      _ = _ := by rw [eq,eq'];ring

lemma of_pairing
    (det : a*d-b*c=2)
    (pairing : ∀ x y u v, rev (a*x+c*y)*(a*u+c*v) + rev (b*x+d*y)*(b*u+d*v)
       = 2*H.inner x y u v) :
    ∃ L : Line, H.Chart L a b c d := by
  obtain ⟨K,h,k⟩:=choose_line det
    (show (2:R) ∣ gram a b by
      refine ⟨H.inner 1 0 1 0,?_⟩
      rw [←pairing,gram,mul_one,mul_one,mul_zero,mul_zero,add_zero,add_zero]
      ring)
    (show (2:R) ∣ gram c d by
      refine ⟨H.inner 0 1 0 1,?_⟩
      rw [←pairing,gram,mul_one,mul_one,mul_zero,mul_zero,zero_add,zero_add]
      ring)
  exact ⟨K,det,Line.det_two det h k,pairing⟩

/-- The two coordinates are inner product with a representing vector
and determinant against it. -/
theorem neighbour (two : H.represents 2) :
    ∃ (L : Line) (a b c d : R), H.Chart L a b c d := by
  obtain ⟨r,s,h⟩:=two
  let a:=rev r*H.a+rev s*rev H.b
  let c:=rev r*H.b+rev s*H.d
  have det : a*r-(-s)*c=2 := by
    rw [←h];unfold a c inner;ring
  have pair (x y u v : R) :
      rev (a*x+c*y)*(a*u+c*v) + rev (-s*x+r*y)*(-s*u+r*v)
        = 2*H.inner x y u v := by
    calc
      _ = H.inner r s r s * H.inner x y u v
          + (1-(H.a*H.d-H.b*rev H.b))*rev (-s*x+r*y)*(-s*u+r*v) := by
            simp only [a,c,inner,map_mul,map_add,map_neg,double_rev,H.ar,H.dr]
            ring
      _ = _ := by rw [h,H.unit,sub_self,zero_mul,zero_mul,add_zero]
  obtain ⟨L,chart⟩:=of_pairing det pair
  exact ⟨L,a,-s,c,r,chart⟩

end Form

#print axioms Form.neighbour
#print axioms Form.Chart.injective

end
end GolayNeighbour
