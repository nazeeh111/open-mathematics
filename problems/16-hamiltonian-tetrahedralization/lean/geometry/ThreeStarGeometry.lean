import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Real determinant tests for the insertion problem at three five-valent
sites. Point rows have order (a,b,c,p) in the projective frame.
We verify the two alternatives for the cyclic case, the strict
determinant inequality in the exception and a planar comparison for
two visits. Establishing the frame from a given hull, the angular
interpretations and the tiling argument are separate written proofs.
-/
namespace ThreeStarGeometry
set_option maxHeartbeats 2000000
abbrev Pt := ℝ × ℝ × ℝ × ℝ

def det (a b c d : Pt) : ℝ :=
  let (i,j,k,l) := a
  let (m,n,o,p) := b
  let (q,r,s,t) := c
  let (u,v,w,x) := d
  (i*n-j*m)*(s*x-t*w) - (i*o-k*m)*(r*x-t*v) + (i*p-l*m)*(r*w-s*v) +
  (j*o-k*n)*(q*x-t*u) - (j*p-l*n)*(q*w-s*u) + (k*p-l*o)*(q*v-r*u)

def a : Pt := (1,0,0,0)
def b : Pt := (0,1,0,0)
def c : Pt := (0,0,1,0)
def p : Pt := (0,0,0,1)

variable {d e f r s t U V W h k l x y z : ℝ}

private theorem positive_of_product {m n : ℝ} (hm : 0 ≤ m) (hn : 0 < m*n) :
    0 < m ∧ 0 < n := by
  by_cases h : m = 0
  · simp [h] at hn
  have mp := lt_of_le_of_ne hm (Ne.symm h)
  refine ⟨mp,?_⟩
  by_contra hc
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hm (le_of_not_gt hc))) hn

theorem positive_coordinates
    (rs : 0 < r) (ss : 0 < s) (ts : 0 < t)
    (up : 0 ≤ U) (vp : 0 ≤ V) (wp : 0 ≤ W)
    (sa : s*t ≤ U*e) (sb : t*r ≤ V*f) (sc : r*s ≤ W*d) :
    0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < U ∧ 0 < V ∧ 0 < W := by
  obtain ⟨u,f₁⟩ := positive_of_product up (lt_of_lt_of_le (mul_pos ss ts) sa)
  obtain ⟨v,f₂⟩ := positive_of_product vp (lt_of_lt_of_le (mul_pos ts rs) sb)
  obtain ⟨w,f₃⟩ := positive_of_product wp (lt_of_lt_of_le (mul_pos rs ss) sc)
  exact ⟨f₃,f₁,f₂,u,v,w⟩

def firstSigns (A B C X Y Z : Pt) :=
  det A B X p < 0 ∧ 0 < det A B b p ∧ det A Z b p < 0 ∧
  det C Y b p < 0 ∧ 0 < det C Z b p

def secondSigns (A B C X Y Z : Pt) :=
  det A B C a < 0 ∧ 0 < det A B C p ∧ det A B a p < 0 ∧
  0 < det A C Z p ∧ det B C Y p < 0 ∧ det B C a b < 0 ∧ det B X a p < 0

def exception (A B C Z : Pt) :=
  det A B a p = 0 ∧ det C Z b p ≤ 0 ∧ det C A a b > 0

/-- All signs outside the old base triangles in rows 3 and 4, or
the corresponding exact alignment with its extra strict sign. -/
theorem cyclic_frame
    (dp : 0 < d) (ep : 0 < e) (fp : 0 < f)
    (rp : 0 < r) (sp : 0 < s) (tp : 0 < t)
    (up : 0 < U) (vp : 0 < V) (wp : 0 < W)
    (xp : 0 ≤ x) (yp : 0 ≤ y) (zp : 0 ≤ z)
    (rz : z < r) (lu : U < l) (sa : s*t ≤ U*e)
    (A B C X Y Z : Pt)
    (ha : A = (d,-s,U,1)) (hb : B = (V,e,-t,1)) (hc : C = (-r,W,f,1))
    (hx : X = (h,-x,-1,1)) (hy : Y = (-1,k,-y,1)) (hz : Z = (-z,-1,l,1))
    (tx : det A B X p < 0) (ty : det B C Y p < 0) (tz : 0 < det A C Z p) :
    firstSigns A B C X Y Z ∨ secondSigns A B C X Y Z ∨ exception A B C Z := by
  have lp := lt_trans up lu
  have zval : det C Z b p = r*l-f*z := by
    rw [hc,hz]; unfold det b p; dsimp; ring
  have aval : det A B a p = s*t-U*e := by
    rw [ha,hb]; unfold det a p; dsimp; ring
  by_cases q : 0 < det C Z b p
  · left
    refine ⟨tx,?_,?_,?_,q⟩
    · rw [ha,hb]; unfold det b p; dsimp
      linarith only [mul_pos up vp, mul_pos dp tp]
    · rw [ha,hz]; unfold det b p; dsimp
      linarith only [mul_nonneg up.le zp, mul_pos dp lp]
    · rw [hc,hy]; unfold det b p; dsimp
      linarith only [fp,mul_nonneg rp.le yp]
  have fu : U < f := by
    by_contra hn
    apply q
    rw [zval]
    have m := mul_le_mul_of_nonneg_right (le_of_not_gt hn) zp
    linarith only [m,mul_lt_mul_of_pos_left lu rp,mul_lt_mul_of_pos_right rz up]
  right
  rcases lt_or_eq_of_le sa with diff|equal
  · left
    refine ⟨?_,?_,by rw [aval]; exact sub_neg.mpr diff,tz,ty,?_,?_⟩
    · have idn : det A B C a = -((e+s)*(f-U)+(t+U)*(W+s)) := by
        rw [ha,hb,hc]; unfold det a; dsimp; ring
      rw [idn]
      exact neg_neg_of_pos (add_pos (mul_pos (add_pos ep sp) (sub_pos.mpr fu))
        (mul_pos (add_pos tp up) (add_pos wp sp)))
    · have idn : det A B C p =
          d*e*f + d*t*W + s*V*f + U*V*W + r*(U*e-s*t) := by
        rw [ha,hb,hc]; unfold det p; dsimp; ring
      rw [idn]
      exact add_pos (add_pos (add_pos (add_pos (mul_pos (mul_pos dp ep) fp)
        (mul_pos (mul_pos dp tp) wp)) (mul_pos (mul_pos sp vp) fp))
        (mul_pos (mul_pos up vp) wp)) (mul_pos rp (sub_pos.mpr diff))
    · rw [hb,hc]; unfold det a b; dsimp; linarith only [tp,fp]
    · rw [hb,hx]; unfold det a p; dsimp
      linarith only [ep,mul_nonneg tp.le xp]
  · right
    refine ⟨by rw [aval,equal,sub_self], le_of_not_gt q,?_⟩
    rw [hc,ha]; unfold det a b; dsimp; linarith only [fu]

/-- In the exceptional case this supplies the sign of ABCc,
and cyclic relabeling gives the other two such signs. -/
theorem central
    (dv : V < d) (ew : W < e) (rp : 0 < r)
    (sp : 0 < s) (vp : 0 < V) (ep : 0 < e) :
    det (d,-s,U,1) (V,e,-t,1) (-r,W,f,1) c < 0 := by
  have idn : det (d,-s,U,1) (V,e,-t,1) (-r,W,f,1) c =
      -((d-V)*(e-W)+(r+V)*(e+s)) := by unfold det c; dsimp; ring
  rw [idn]
  exact neg_neg_of_pos (add_pos (mul_pos (sub_pos.mpr dv) (sub_pos.mpr ew))
    (mul_pos (add_pos rp vp) (add_pos ep sp)))

/-- The last comparison when all four labels a,c,Y,p are coplanar.
Here the row for a is (0,0), b=(1,0), c=(0,1), Y=(0,y),
Z=(-v,-w), C=(-s,-t), B=(i,j), and A=(g,-h). -/
abbrev Plane := ℝ × ℝ
def area (a b c : Plane) :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem two_visits {s t i j v w y g h : ℝ}
    (sp : 0 < s) (tn : 0 ≤ t) (vp : 0 < v) (yp : 1 < y)
    (jp : 0 ≤ j) (ij : 1 < i+j) (hp : 0 < h)
    (za : 0 < s*w-t*v) (zc : v-s < s*w-t*v)
    (yc : s*w-t*v ≤ y*(v-s)) (bc : s*(j-1) ≤ i*(t+1))
    (az : 0 < v*h+w*g)
    (tip : 0 < area (-v,-w) (g,-h) (-s,-t)) :
    (0 < i*y ∧ 0 < g*j+h*i) ∨
    (0 < area (i,j) (-s,-t) (-v,-w) ∧
     0 < area (g,-h) (i,j) (-v,-w)) := by
  have yp' : 0 < y := by linarith only [yp]
  have vs : 0 < v-s := by
    by_contra hv
    linarith only [za,yc,mul_nonpos_of_nonneg_of_nonpos yp'.le (le_of_not_gt hv)]
  have wp : 0 < w := by
    by_contra hw
    linarith only [za,mul_nonneg tn vp.le,
      mul_nonpos_of_nonneg_of_nonpos sp.le (le_of_not_gt hw)]
  have ip : 0 < i := by
    by_contra hi
    have im := le_of_not_gt hi
    have j1 : 0 < j-1 := by linarith only [ij,im]
    linarith only [bc,mul_pos sp j1,
      mul_nonpos_of_nonpos_of_nonneg im (show 0 ≤ t+1 by linarith only [tn])]
  rcases lt_or_ge 0 (g*j+h*i) with gj|gj
  · exact .inl ⟨mul_pos ip yp',gj⟩
  have jpos : 0 < j := by
    rcases lt_or_eq_of_le jp with ok|ok
    · exact ok
    rw [← ok,mul_zero,zero_add] at gj
    exact False.elim ((not_lt.mpr gj) (mul_pos hp ip))
  have pos : 0 < v*j-w*i := by
    by_contra hn
    have x := mul_pos az jpos
    have k := mul_nonpos_of_nonneg_of_nonpos wp.le gj
    have l := mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hn)
    linarith only [x,k,l]
  have zbc : 0 < area (-v,-w) (i,j) (-s,-t) := by
    have hh : 0 < (s+i)*(s*w-t*v-(v-s)) := mul_pos (add_pos sp ip) (sub_pos.mpr zc)
    have he := mul_le_mul_of_nonneg_left bc vs.le
    have hs : 0 < s*area (-v,-w) (i,j) (-s,-t) := by
      unfold area; dsimp
      linarith only [hh,he]
    exact (positive_of_product sp.le hs).2
  have val : (s*w-t*v)*area (g,-h) (i,j) (-v,-w) =
      (v*h+w*g)*area (-v,-w) (i,j) (-s,-t) +
      area (-v,-w) (g,-h) (-s,-t)*(v*j-w*i) := by
    unfold area; dsimp; ring
  right
  refine ⟨?_,(positive_of_product za.le (show 0 <
    (s*w-t*v)*area (g,-h) (i,j) (-v,-w) by
      rw [val]; exact add_pos (mul_pos az zbc) (mul_pos tip pos))).2⟩
  have idn : area (i,j) (-s,-t) (-v,-w) = area (-v,-w) (i,j) (-s,-t) := by
    unfold area; dsimp; ring
  rw [idn]
  exact zbc

#print axioms two_visits
#print axioms positive_coordinates
#print axioms cyclic_frame
#print axioms central
end ThreeStarGeometry
