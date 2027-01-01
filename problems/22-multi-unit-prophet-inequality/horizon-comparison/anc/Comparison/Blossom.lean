import Comparison.Chain

/-! Subdivide the parent independently of the child interpolation.
The three coefficients of a restricted quadratic are given by
evaluating its symmetric bilinear form on the two new endpoints. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500

def blockForm (c : Block) (i j : ℤ) :=
  (c.b-i)*(c.b-j)*c.v.l+((i-c.a)*(c.b-j)+(j-c.a)*(c.b-i))*c.v.m+
    (i-c.a)*(j-c.a)*c.v.r

def inside (c x : Block) : Bool :=
  let d := (c.b-c.a)^2
  decide (c.a < c.b ∧ c.a ≤ x.a ∧ x.a ≤ c.b ∧ c.a ≤ x.b ∧ x.b ≤ c.b ∧
    d*x.v.l ≤ blockForm c x.a x.a ∧ d*x.v.m ≤ blockForm c x.a x.b ∧
    d*x.v.r ≤ blockForm c x.b x.b)

noncomputable def eval2 (f : Controls) (p q : ℝ) :=
  (1-p)*(1-q)*f.left+(p*(1-q)+q*(1-p))*f.mid+p*q*f.right

variable {c x : Block} {Y S D p q t : ℝ} {cs : List Block} {W : ℝ → ℝ}
  {i j k : ℤ} {u f : Controls}

theorem portion (a : u.left ≤ eval2 f p p) (b : u.mid ≤ eval2 f p q)
    (d : u.right ≤ eval2 f q q) (h : t ∈ Icc (0:ℝ) 1) :
    u.atPoint t ≤ f.atPoint (lerp p q t) := by
  have l := mul_le_mul_of_nonneg_left a (sq_nonneg (1-t))
  have m := mul_le_mul_of_nonneg_left b
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.1) (sub_nonneg.mpr h.2))
  have r := mul_le_mul_of_nonneg_left d (sq_nonneg t)
  unfold eval2 at l m r
  unfold Controls.atPoint lerp
  linarith only [l,m,r]

noncomputable def fraction (c : Block) (i : ℤ) :=
  ((i:ℝ)-c.a)/((c.b:ℝ)-c.a)

theorem blockForm_cast (h : c.a < c.b) (dp : 0 < D)
    (v : (c.b-c.a)^2*k ≤ blockForm c i j) :
    (k:ℝ)/D ≤ eval2 (c.v.real D) (fraction c i) (fraction c j) := by
  have g := (Int.cast_le (R:=ℝ)).mpr v
  unfold blockForm at g
  push_cast at g
  have ep := sub_pos.mpr (show (c.a:ℝ) < c.b by exact_mod_cast h)
  simp only [fraction,Three.real,eval2]
  field_simp
  rw [div_le_div_iff₀ dp (mul_pos (mul_pos ep ep) dp)]
  linarith only [mul_le_mul_of_nonneg_right g dp.le]

theorem fraction_range (h : c.a < c.b) (l : c.a ≤ i) (r : i ≤ c.b) :
    fraction c i ∈ Icc (0:ℝ) 1 := by
  have e := sub_pos.mpr (show (c.a:ℝ) < c.b by exact_mod_cast h)
  unfold fraction
  exact ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast l)) e.le,
    (div_le_one e).mpr (sub_le_sub (by exact_mod_cast r) le_rfl)⟩

theorem lerp_nested (l : p ∈ Icc (0:ℝ) 1) (r : q ∈ Icc (0:ℝ) 1)
    (h : t ∈ Icc (0:ℝ) 1) : lerp p q t ∈ Icc (0:ℝ) 1 := by
  have tl := sub_nonneg.mpr h.2
  exact ⟨add_nonneg (mul_nonneg tl l.1) (mul_nonneg h.1 r.1), by
    unfold lerp
    linarith only [mul_le_mul_of_nonneg_left l.2 tl,mul_le_mul_of_nonneg_left r.2 h.1]⟩

theorem inside_lower (yp : 0 < Y) (sp : 0 < S) (v : inside c x = true)
    (im : Image Y S cs W) (hc : c ∈ cs) (h : t ∈ Icc (0:ℝ) 1) :
    (x.piece Y S).data.atPoint t ≤
      W (lerp (x.piece Y S).lo (x.piece Y S).hi t) := by
  simp only [inside,decide_eq_true_eq] at v
  obtain ⟨d,a,b,e,f,l,m,r⟩ := v
  have dp : 0 < 2*Y*S := by positivity
  have u := lerp_nested (fraction_range d a b) (fraction_range d e f) h
  have eq : lerp (x.piece Y S).lo (x.piece Y S).hi t =
      lerp (c.piece Y S).lo (c.piece Y S).hi (lerp (fraction c x.a) (fraction c x.b) t) := by
    have ep := sub_pos.mpr (show (c.a:ℝ) < c.b by exact_mod_cast d)
    simp only [Block.piece,fraction,lerp]
    field_simp
    ring
  rw [eq,im c hc _ u]
  exact portion (u:=x.v.real (2*Y*S)) (blockForm_cast d dp l)
    (blockForm_cast d dp m) (blockForm_cast d dp r) h

#print axioms inside_lower
end Prophet58.Encounter.Wait.Integer
