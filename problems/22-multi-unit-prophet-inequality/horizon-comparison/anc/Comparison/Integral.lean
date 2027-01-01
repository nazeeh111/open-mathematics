import Comparison.Supports

/-! Integer arithmetic for the triangle test. A single positive
denominator can be removed from every coefficient of a patch. -/
namespace Prophet58.Encounter.Wait.Integer
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

def side (a b d : ℤ) : Bool :=
  decide (0 ≤ a ∧ 0 ≤ b ∧ (0 ≤ d ∨ d*d ≤ a*b))

def pivot (a b c d e f : ℤ) : Bool :=
  decide (0 < a) && side (a*b-d*d) (a*c-e*e) (a*f-d*e)

def triangle (a b c d e f : ℤ) : Bool :=
  side a b d && side a c e && side b c f &&
    (decide ((0 ≤ d ∧ 0 ≤ e) ∨ (0 ≤ d ∧ 0 ≤ f) ∨ (0 ≤ e ∧ 0 ≤ f)) ||
      pivot a b c d e f || pivot b a c d f e || pivot c a b e f d)

def square (a b c d e f : ℤ) : Bool :=
  triangle a c e b d (b+d-a+f) &&
  triangle (c+e-a+2*f) e c (b+e-a+f) (d+c-a+f) (b+d-a+f)

variable {a b c d e f : ℤ}

theorem side_cast (h : side a b d = true) : Side a b d := by
  rw [side,decide_eq_true_eq] at h
  unfold Side
  exact_mod_cast h

theorem pivot_cast (h : pivot a b c d e f = true) : hinge a b c d e f := by
  rw [pivot,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨by exact_mod_cast h.1,by simpa only [Int.cast_sub,Int.cast_mul] using side_cast h.2⟩

theorem triangle_cast (h : triangle a b c d e f = true) :
    Triangle a b c d e f := by
  simp only [triangle,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  refine ⟨side_cast h.1.1.1,side_cast h.1.1.2,side_cast h.1.2,?_⟩
  rcases h.2 with ((g|g)|g)|g
  · rcases g with v|v|v
    · left;exact_mod_cast v
    · right;left;exact_mod_cast v
    · right;right;left;exact_mod_cast v
  · exact Or.inr (Or.inr (Or.inr (Or.inl (pivot_cast g))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pivot_cast g)))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pivot_cast g)))))

theorem square_cast (h : square a b c d e f = true) :
    Square a b c d e f := by
  rw [square,Bool.and_eq_true] at h
  constructor
  · simpa only [Int.cast_add,Int.cast_sub] using triangle_cast h.1
  · simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using triangle_cast h.2

theorem scaled {r : Ray} {c₀ : Piece} {s : ℝ} (pos : 0 < s)
    (ea : (a:ℝ) = s*(r.intercept.left+r.lo*c₀.lo-c₀.data.left))
    (eb : (b:ℝ) = s*(r.intercept.mid+(r.lo+r.hi)/2*c₀.lo-c₀.data.left))
    (ec : (c:ℝ) = s*(r.intercept.right+r.hi*c₀.lo-c₀.data.left))
    (ed : (d:ℝ) = s*(r.intercept.left+r.lo*((c₀.lo+c₀.hi)/2)-c₀.data.mid))
    (ee : (e:ℝ) = s*(r.intercept.left+r.lo*c₀.hi-c₀.data.right))
    (ef : (f:ℝ) = s*((r.hi-r.lo)*(c₀.hi-c₀.lo)/2))
    (h : square a b c d e f = true)
    {p z : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    c₀.data.atPoint z ≤ r.atPoint p (lerp c₀.lo c₀.hi z) := by
  have k := (square_cast h).nonneg hp.1 hp.2 hz.1 hz.2
  rw [ea,eb,ec,ed,ee,ef] at k
  apply le_of_mul_le_mul_left _ pos
  unfold patch at k
  unfold Ray.atPoint Controls.atPoint lerp
  linarith only [k]

#print axioms scaled
end
end Prophet58.Encounter.Wait.Integer
