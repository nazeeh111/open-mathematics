import EightPacking
import EightTests

/-!
# Separation and equality for the six-cell test

Six affine planes suffice to separate the fifteen pairs of tetrahedra.
Evaluating a separating affine function on a strict convex combination
shows that the pair cannot share any rational interior point.
-/

namespace EightPoints.Packing
open ExteriorPath

abbrev Plane := Int × Int × Int × Int

def value (p : Plane) (v : Point) : Int :=
  p.1 * v.1 + p.2.1 * v.2.1 + p.2.2.1 * v.2.2 + p.2.2.2

def scaled (p : Plane) (q : Sample) : Int :=
  p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2

def neg (p : Plane) : Plane :=
  (-p.1,-p.2.1,-p.2.2.1,-p.2.2.2)

/-- A nonnegative affine function on the cell, positive at some vertex. -/
def Above (p : Plane) (t : Tet) : Prop :=
  let f := fun v => value p (point v)
  0 ≤ f t.1 ∧ 0 ≤ f t.2.1 ∧ 0 ≤ f t.2.2.1 ∧ 0 ≤ f t.2.2.2 ∧
  0 < f t.1 + f t.2.1 + f t.2.2.1 + f t.2.2.2

private theorem weighted_add (t : Tet) (w : Weights) (f g : Point → Int) :
    weighted t w (fun p => f p + g p) = weighted t w f + weighted t w g := by
  simp only [weighted,Int.mul_add]
  omega

private theorem weighted_mul (t : Tet) (w : Weights) (a : Int) (f : Point → Int) :
    weighted t w (fun p => a * f p) = a * weighted t w f := by
  simp only [weighted,Int.mul_add]
  rw [Int.mul_left_comm w.1 a,Int.mul_left_comm w.2.1 a,
      Int.mul_left_comm w.2.2.1 a,Int.mul_left_comm w.2.2.2 a]

private theorem weighted_const (t : Tet) (w : Weights) (a : Int) :
    weighted t w (fun _ => a) = mass w * a := by
  simp only [weighted,mass,Int.add_mul]

theorem evaluate_plane {q : Sample} {t : Tet} {w : Weights}
    (cert : Barycentric q t w) (p : Plane) :
    mass w * scaled p q = q.2.2.2 * weighted t w (value p) := by
  obtain ⟨_,_,_,_,_,x,y,z⟩ := cert
  unfold value scaled
  rw [weighted_add,weighted_add,weighted_add,weighted_mul,weighted_mul,weighted_mul,weighted_const]
  simp only [Int.mul_add]
  rw [Int.mul_left_comm (mass w) p.1,x,
      Int.mul_left_comm (mass w) p.2.1,y,
      Int.mul_left_comm (mass w) p.2.2.1,z,
      Int.mul_left_comm (mass w) p.2.2.2,Int.mul_comm (mass w) q.2.2.2,
      Int.mul_left_comm p.1 q.2.2.2,Int.mul_left_comm p.2.1 q.2.2.2,
      Int.mul_left_comm p.2.2.1 q.2.2.2,Int.mul_left_comm p.2.2.2 q.2.2.2,
      Int.mul_comm p.2.2.2 (mass w)]

private theorem part {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : b ≤ a*b := by
  have h := Int.mul_nonneg (show 0 ≤ a-1 by omega) hb
  rw [Int.sub_mul,Int.one_mul] at h
  omega

theorem positive {q : Sample} {t : Tet} {p : Plane} (h : Above p t) (inside : Interior q t) :
    0 < scaled p q := by
  obtain ⟨w,cert⟩ := inside
  have eq := evaluate_plane cert p
  obtain ⟨den,a,b,c,d,_⟩ := cert
  simp only [Above] at h
  obtain ⟨i,j,k,l,hpos⟩ := h
  have pos : 0 < weighted t w (value p) := by
    have ai := part a i
    have bj := part b j
    have ck := part c k
    have dl := part d l
    unfold weighted
    omega
  have m : 0 ≤ mass w := by unfold mass; omega
  have y := Int.mul_pos den pos
  by_cases bad : scaled p q ≤ 0
  · have v := Int.mul_nonneg m (show 0 ≤ -scaled p q by omega)
    rw [Int.mul_neg] at v
    omega
  omega

def SeparatedBy (planes : List Plane) (s t : Tet) : Prop :=
  ∃ p ∈ planes, (Above p s ∧ Above (neg p) t) ∨ (Above p t ∧ Above (neg p) s)

theorem disjoint_of_planes (planes : List Plane) {T : List Tet}
    (ok : T.Pairwise (SeparatedBy planes)) : Disjoint T := by
  apply ok.imp
  intro s t sep q left right
  obtain ⟨p,_,either⟩ := sep
  have op : scaled (neg p) q = -scaled p q := by
    simp only [scaled,neg,Int.neg_mul]
    omega
  rcases either with h|h
  · have a := positive h.1 left
    have b := positive h.2 right
    omega
  · have a := positive h.1 right
    have b := positive h.2 left
    omega

end EightPoints.Packing

namespace EightPoints.Tests
open ExteriorPath Packing

/-- The planes through 123, 125, 127, 235, 237 and 257. -/
def planes : List Plane := [
  (0,0,1,0),(2,2,3,-10),(1,1,1,-5),(-2,0,3,0),(-1,0,0,0),(-4,-3,-3,15)]

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem planes_ok : witness.Pairwise (SeparatedBy planes) := by
  unfold SeparatedBy Above
  decide

theorem packing : Packing.Disjoint witness :=
  disjoint_of_planes planes planes_ok

theorem sharp : Balanced witness ∧ Packing.Disjoint witness ∧
    total slots witness = 9 ∧ ¬ Hamilton (allowed touches) (allNodes witness marks) ∧
    (∀ m ∈ marks, Hamilton adjacency (allNodes witness (marks.erase m))) :=
  ⟨attainable.1,packing,attainable.2.1,Packing.no_path_clique sorted packing,each_deletion⟩

#print axioms planes_ok
#print axioms packing
#print axioms sharp

end EightPoints.Tests
