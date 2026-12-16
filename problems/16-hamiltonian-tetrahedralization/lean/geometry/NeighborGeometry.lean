import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The sign argument for two locked pentagons. Lowercase a through f stand
for rim vertices 0 through 5. Every coordinate is a real number. No
assumption of general position is used. The hypotheses in 'overlap' are
the eight positive surface triangles, the choice of orientation at the
shared lock, and the stated successes and failures of the spoke tests.
-/
namespace NeighborGeometry

abbrev Pt := ℝ × ℝ
def o (a b c : Pt) : ℝ := (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private theorem cancelPos {h z : ℝ} (hp : 0 < h) (hz : 0 < h*z) : 0 < z := by
  by_contra hn
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hn))) hz

private theorem cancelNonpos {h z : ℝ} (hp : 0 < h) (hz : h*z ≤ 0) : z ≤ 0 := by
  by_contra hn
  exact (not_lt.mpr hz) (mul_pos hp (lt_of_not_ge hn))

private theorem rev (a b c : Pt) : o a b c = -o a c b := by unfold o; ring

set_option maxHeartbeats 1800000

/-- The triangle ade must have positive orientation. This proof
homogenizes the coordinates in the frame y=(-1,0), a=(0,0), d=(0,1). -/
theorem rightSide (a d e f x y : Pt)
    (h : 0 < o x a d) (b : 0 < o x y a) (c : 0 < o y x d)
    (t : 0 < o y d e) (g : 0 < o y e f) (z : 0 < o y f a)
    (lockA : 0 < o f a x → o y f x ≤ 0)
    (lockE : 0 < o d e f → o y d f ≤ 0) : 0 < o a d e := by
  by_contra hn
  let H := o y a d
  let r := -o a d e
  let w := o y d f + o y f a
  have Hs : H = o x a d + o x y a + o y x d := by unfold H o; ring
  have Hpos : 0 < H := by linarith only [h,b,c,Hs]
  have sr : 0 ≤ r := neg_nonneg.mpr (le_of_not_gt hn)
  have pos : 0 < H+r := by linarith only [sr,Hpos]
  have hs : o y a e = H+r+o y d e := by unfold H r o; ring
  have s : 0 < o y a e := by linarith only [hs,pos,t]
  have eq : H*o y e f = o y a e*w - (H+r)*o y f a := by
    unfold H w r o; ring
  have wp : 0 < w := cancelPos s (by linarith only [eq, mul_pos Hpos g, mul_pos pos z])
  have sum : 0 < H+w := add_pos Hpos wp
  have eq₁ : H*o f a x = o x y a*(H+w) + o x a d*o y f a := by
    unfold H w o; ring
  have fa := lockA (cancelPos Hpos (by rw [eq₁]; exact add_pos (mul_pos b sum) (mul_pos h z)))
  have eq₂ : H*o y f x = -o x y a*o y d f + o y f a*o y x d := by
    unfold H o; ring
  have yf : 0 < o y d f := cancelPos b (by
    linarith only [eq₂, mul_nonpos_of_nonneg_of_nonpos Hpos.le fa,mul_pos z c])
  have eq₃ : H*o d e f = o y d e*(H+w) + r*o y d f := by
    unfold H w r o; ring
  have df : 0 < o d e f := cancelPos Hpos (by
    linarith only [eq₃, mul_pos t sum, mul_nonneg sr yf.le])
  exact (not_lt.mpr (lockE df)) yf

/-- The aligned case branches to one of the two extra strict flips. -/
theorem aligned (a b c d e f x y : Pt)
    (xy : o x b y = 0) (align : o y a e = 0 ∨ o y f x = 0)
    (xad : 0 < o y a d) (de : 0 < o y d e) (ef : 0 < o y e f)
    (abc : o a b c ≤ 0) (bc : 0 < o x b c) (cy : 0 < o x c y)
    (ey : 0 < o y x e) (byc : 0 < o b c y) (ce : 0 < o x c e) :
    (0 < o b c e ∧ 0 < o x b e) ∨ (0 < o c e f ∧ 0 < o y c f) := by
  have xb : 0 < o x b e := by
    have eq : o x c y * o x b e = o x b c * o y x e + o x c e * o x b y := by
      unfold o; ring
    exact cancelPos cy (by rw [eq, xy, mul_zero, add_zero]; exact mul_pos bc ey)
  by_cases h : 0 < o b c e
  · exact .inl ⟨h,xb⟩
  have ns := le_of_not_gt h
  rcases align with ae | fx
  · have eq : o y a d * o b c e = o b c y * (o y a d + o y d e)
        + o y a e * (o b c d - o b c y) - o y d e * o a b c := by unfold o; ring
    rw [ae, zero_mul] at eq
    exfalso
    linarith only [eq,mul_pos byc (add_pos xad de),
      mul_nonpos_of_nonneg_of_nonpos de.le abc, mul_nonpos_of_nonneg_of_nonpos xad.le ns]
  right
  have eq : o y x e * o y c f = o x c y * o y e f - o y f x * o y c e := by
    unfold o; ring
  have cf : 0 < o y c f := cancelPos ey (by rw [eq,fx,zero_mul,sub_zero]; exact mul_pos cy ef)
  refine ⟨?_,cf⟩
  have ab : o x c y * o b c e + o x b c * o y c e =
      (o x c y + o x b c)*o x c e - o x b y*o x c e := by
    unfold o; ring
  rw [xy,zero_mul] at ab
  have bigger : 0 < o y c e - o x c e := cancelPos bc (by
    linarith only [ab,mul_pos cy ce,mul_nonpos_of_nonneg_of_nonpos cy.le ns])
  have pos : 0 < o y c e := by linarith only [bigger,ce]
  have bf : o y c f * o x c e + o x c y * o c e f =
      (o y c f + o x c y)*o y c e + o y f x*o y c e := by
    unfold o; ring
  rw [fx,zero_mul] at bf
  exact cancelPos cy (by linarith only [bf, mul_pos cf bigger,mul_pos cy pos])

#print axioms rightSide
#print axioms aligned


/-- The four positive tests for the two orders of the flips at d.
The last disjunction gives precisely the alternatives used for the
remaining path requests, including a switch when x is on by. -/
theorem overlap (a b c d e f x y : Pt)
    (h₀ : 0 < o x a b) (h₁ : 0 < o x b c) (h₂ : 0 < o x c d)
    (h₃ : 0 < o y d e) (h₄ : 0 < o y e f) (h₅ : 0 < o y f a)
    (h₆ : 0 < o x y a) (h₇ : 0 < o y x d)
    (orient : 0 ≤ o x a d)
    (xd : 0 < o c d y ∧ 0 < o x c y)
    (yd : 0 < o x d e ∧ 0 < o y x e)
    (lockXA : 0 < o y a b → o x y b ≤ 0)
    (lockXB : 0 < o x a c → o a b c ≤ 0)
    (lockXC : 0 < o x b d → o b c d ≤ 0)
    (lockYA : 0 < o f a x → o y f x ≤ 0)
    (lockYE : 0 < o d e f → o y d f ≤ 0) :
    0 < o x a d ∧ 0 < o b c y ∧ 0 < o c d e ∧ 0 < o x c e ∧ 0 < o y c e ∧
    ((0 < o x b y) ∨
     (o x b y = 0 ∧ o y a e ≠ 0 ∧ o y f x ≠ 0) ∨
     (0 < o b c e ∧ 0 < o x b e) ∨ (0 < o c e f ∧ 0 < o y c f)) := by
  obtain ⟨cdy,cy⟩ := xd
  obtain ⟨de,ey⟩ := yd
  have ac : 0 < o x a c := by
    have eq : o y x d*o x a c = o x a d*o x c y + o x y a*o x c d := by
      unfold o; ring
    exact cancelPos h₇ (by linarith only [eq, mul_nonneg orient cy.le,mul_pos h₆ h₂])
  have bd : 0 < o x b d := by
    have eq : o x a c * o x b d = o x a b*o x c d + o x a d*o x b c := by
      unfold o; ring
    exact cancelPos ac (by linarith only [eq, mul_nonneg orient h₁.le,mul_pos h₀ h₂])
  have abc := lockXB ac
  have bcd := lockXC bd
  have abd : o a b d ≤ 0 := by
    have eq : o x b c * o a b d = o x b d * o a b c + o x a b * o b c d := by
      unfold o; ring
    exact cancelNonpos h₁ (by
      rw [eq]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos bd.le abc)
        (mul_nonpos_of_nonneg_of_nonpos h₀.le bcd))
  have acd : o a c d ≤ 0 := by
    have eq : o x b c * o a c d = o x c d * o a b c + o x a c * o b c d := by
      unfold o; ring
    exact cancelNonpos h₁ (by
      rw [eq]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₂.le abc)
        (mul_nonpos_of_nonneg_of_nonpos ac.le bcd))
  have xad : 0 < o x a d := by
    have eq : o x a d = o x a b + o x b d - o a b d := by unfold o; ring
    linarith only [eq,abd,h₀,bd]
  have yad : 0 < o y a d := by
    have eq : o y a d = o x a d + o x y a + o y x d := by unfold o; ring
    linarith only [eq,xad,h₆,h₇]
  have yab : 0 < o y a b := by
    have eq : o x a d * o y a b = o x a b*o y a d - o x y a*o a b d := by
      unfold o; ring
    exact cancelPos xad (by
      linarith only [eq, mul_pos h₀ yad, mul_nonpos_of_nonneg_of_nonpos h₆.le abd])
  have bcy : 0 < o b c y := by
    have eq : o x a d * o b c y = o x b c * o y a d -
        o y x d * o a b c - o x y a * o b c d := by unfold o; ring
    exact cancelPos xad (by
      linarith only [eq,mul_pos h₁ yad,mul_nonpos_of_nonneg_of_nonpos h₇.le abc,
        mul_nonpos_of_nonneg_of_nonpos h₆.le bcd])
  have ade := rightSide a d e f x y xad h₆ h₇ h₃ h₄ h₅ lockYA lockYE
  have cde : 0 < o c d e := by
    have eq : o x a d * o c d e = o x c d*o a d e - o x d e*o a c d := by
      unfold o; ring
    exact cancelPos xad (by
      linarith only [eq, mul_pos h₂ ade, mul_nonpos_of_nonneg_of_nonpos de.le acd])
  have ce : 0 < o x c e := by
    have eq : o y x d * o x c e = o x c d * o y x e + o x c y * o x d e := by
      unfold o; ring
    exact cancelPos h₇ (by linarith only [eq,mul_pos h₂ ey,mul_pos cy de])
  have yce : 0 < o y c e := by
    have eq : o y x d * o y c e = o x c y * o y d e + o c d y * o y x e := by
      unfold o; ring
    exact cancelPos h₇ (by linarith only [eq,mul_pos cy h₃,mul_pos cdy ey])
  refine ⟨xad,bcy,cde,ce,yce,?_⟩
  have sign : 0 ≤ o x b y := by rw [rev]; exact neg_nonneg.mpr (lockXA yab)
  rcases sign.eq_or_lt with eq | pos
  · right
    by_cases h : o y a e = 0 ∨ o y f x = 0
    · exact .inr (aligned a b c d e f x y eq.symm h yad h₃ h₄ abc h₁ cy ey bcy ce)
    · exact .inl ⟨eq.symm,fun l => h (.inl l),fun r => h (.inr r)⟩
  · exact .inl pos

#print axioms overlap

/-- In the moving frame u=(0,0), v=(1,0), c=(0,1) put q=(2,-b).
These are the strictly positive barycentric coefficients of v on u,q,c. -/
theorem step (b : ℝ) (hb : 0 < b) (hh : b < 1) :
    ∃ i j k : ℝ, 0 < i ∧ 0 < j ∧ 0 < k ∧
      i+j+k = 1 ∧ j*2 = 1 ∧ j*(-b)+k = 0 := by
  exact ⟨(1-b)/2,1/2,b/2,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith⟩

/-- No segment from q to an old point (s,t) satisfying the displayed
bound can cross the old side uv. Its line crosses the axis beyond v. -/
theorem outside (b s t r : ℝ) (hb : 0 < b) (ht : 0 < t)
    (small : b*(1-s) < t) (axis : (1-r)*(-b)+r*t = 0) :
    1 < (1-r)*2 + r*s := by
  have h : (t+b)*((1-r)*2 + r*s - 1) =
      t - b*(1-s) + (s-2)*((1-r)*(-b)+r*t) := by ring
  rw [axis] at h
  have pos := cancelPos (add_pos ht hb) (show 0 < (t+b)*((1-r)*2 + r*s - 1) by
    linarith only [small,h])
  linarith

/-- A second trim in the degree-four case where x is on the positive
diagonal from b to y. -/
theorem alignedRay (b y d : Pt) (r : ℝ) (h : 0 < r) (k : r < 1)
    (x : Pt) (x₁ : x.1 = (1-r)*b.1+r*y.1) (x₂ : x.2 = (1-r)*b.2+r*y.2)
    (hxd : 0 < o y x d) : 0 < o x b d := by
  have eq : (1-r)*o x b d = r*o y x d := by
    unfold o
    rw [x₁,x₂]
    ring
  exact cancelPos (sub_pos.mpr k) (by rw [eq]; exact mul_pos h hxd)

#print axioms step
#print axioms outside
#print axioms alignedRay

end NeighborGeometry
