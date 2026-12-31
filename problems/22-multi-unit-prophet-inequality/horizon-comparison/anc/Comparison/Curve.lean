import Comparison.Surface

/-!
A quadratic family of profiles, with two offsets that can vary linearly.
The four cubic coefficients combine costs *before* the price is checked.
Thus the two middle tests need neither of the cross terms to pass alone.
-/
namespace Prophet58.Support.Curve
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

def avg (t x y : ℝ) := (1-t)*x+t*y
def quad (t x y z : ℝ) := avg t (avg t x y) (avg t y z)
def cubic (t a b c d : ℝ) := avg t (quad t a b c) (quad t b c d)

variable {t x y z a b c d u v : ℝ} {U V : ℝ → ℝ}

theorem avg_le (lo : 0 ≤ t) (hi : t ≤ 1) (p : x ≤ u) (q : y ≤ v) :
    avg t x y ≤ avg t u v :=
  add_le_add (mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left q lo)

theorem quad_le (lo : 0 ≤ t) (hi : t ≤ 1) (p : x ≤ a) (q : y ≤ b) (r : z ≤ c) :
    quad t x y z ≤ quad t a b c :=
  avg_le lo hi (avg_le lo hi p q) (avg_le lo hi q r)

theorem raise (lo : 0 ≤ t) (hi : t ≤ 1)
    (p : a ≤ x) (r : d ≤ z) (l : 3*b ≤ x+2*y) (h : 3*c ≤ 2*y+z) :
    cubic t a b c d ≤ quad t x y z := by
  have bl : b ≤ (x+2*y)/3 := by linarith only [l]
  have cl : c ≤ (2*y+z)/3 := by linarith only [h]
  refine (avg_le lo hi (quad_le lo hi p bl cl) (quad_le lo hi bl cl r)).trans_eq ?_
  unfold quad avg
  ring

theorem chord (g : Supported U) (lo : 0 ≤ t) (hi : t ≤ 1) :
    U (avg t x y) ≤ avg t (U x) (U y) := by
  obtain ⟨s,h⟩ := g (avg t x y)
  apply le_trans _ (avg_le lo hi (h x) (h y))
  unfold avg
  exact le_of_eq (by ring)

structure Frame where
  U : ℝ → ℝ
  V : ℝ → ℝ
  A : ℝ
  slope : ℝ
  B : ℝ
  tilt : ℝ
  fee : ℝ

def along (t : ℝ) (f g h : Frame) : Frame where
  U x := quad t (f.U x) (g.U x) (h.U x)
  V x := quad t (f.V x) (g.V x) (h.V x)
  A := quad t f.A g.A h.A
  slope := quad t f.slope g.slope h.slope
  B := quad t f.B g.B h.B
  tilt := quad t f.tilt g.tilt h.tilt
  fee := quad t f.fee g.fee h.fee

def excess (f : Frame) (q u v l : ℝ) :=
  (f.U (q+u) - (f.A+u*f.slope)) + l*(f.V (q-v)-(f.B-v*f.tilt))

def Four (f g h : Frame) (q u v w z : ℝ) (j : ℕ) : Prop :=
  ∀ l : ℝ, 0 ≤ l →
    excess f q u v l ≤ f.fee*l^(j+1) ∧
    excess f q w z l + 2*excess g q u v l ≤ (f.fee+2*g.fee)*l^(j+1) ∧
    2*excess g q w z l + excess h q u v l ≤ (2*g.fee+h.fee)*l^(j+1) ∧
    excess h q w z l ≤ h.fee*l^(j+1)

variable {f g h : Frame} {q w l : ℝ} {j : ℕ}

theorem begin_end (a : Supported f.U) (b : Supported f.V)
    (lo : 0 ≤ t) (hi : t ≤ 1) (hl : 0 ≤ l) :
    excess f q (avg t u w) (avg t v z) l ≤
      avg t (excess f q u v l) (excess f q w z l) := by
  have e := chord (x:=q+u) (y:=q+w) a lo hi
  have y := chord (x:=q-v) (y:=q-z) b lo hi
  rw [show avg t (q+u) (q+w) = q+avg t u w by unfold avg; ring] at e
  rw [show avg t (q-v) (q-z) = q-avg t v z by unfold avg; ring] at y
  have r := mul_le_mul_of_nonneg_left y hl
  unfold excess avg at *
  linarith only [e,r]

theorem level :
    excess (along t f g h) q u v l =
      quad t (excess f q u v l) (excess g q u v l) (excess h q u v l) := by
  simp only [along,excess,quad,avg]
  ring

theorem interchange :
    quad t (avg t x a) (avg t y b) (avg t z c) =
      cubic t x ((a+2*y)/3) ((2*b+z)/3) c := by
  unfold cubic quad avg
  ring

theorem bound (v₀ : Supported f.U) (v₁ : Supported g.U) (v₂ : Supported h.U)
    (w₀ : Supported f.V) (w₁ : Supported g.V) (w₂ : Supported h.V)
    (lo : 0 ≤ t) (hi : t ≤ 1) (r : Four f g h q u v w z j) (hl : 0 ≤ l) :
    excess (along t f g h) q (avg t u w) (avg t v z) l ≤
      (along t f g h).fee*l^(j+1) := by
  rw [level]
  refine (quad_le lo hi (begin_end v₀ w₀ lo hi hl) (begin_end v₁ w₁ lo hi hl)
    (begin_end v₂ w₂ lo hi hl)).trans ?_
  rw [interchange]
  obtain ⟨a,b,c,d⟩ := r l hl
  refine (raise (y:=g.fee*l^(j+1)) lo hi a d ?_ ?_).trans_eq ?_
  · linarith only [b]
  · linarith only [c]
  simp only [along,quad,avg]
  ring

def data (K M μ : ℝ) (U V : ℝ → ℝ) (A s : ℝ) : Frame :=
  ⟨fun x => M*U x,fun x => K*V x,M*A,M*s,K*A,K*s,μ⟩

theorem test {K M μ A s : ℝ}
    (v₀ : Supported f.U) (v₁ : Supported g.U) (v₂ : Supported h.U)
    (w₀ : Supported f.V) (w₁ : Supported g.V) (w₂ : Supported h.V)
    (lo : 0 ≤ t) (hi : t ≤ 1) (r : Four f g h q u v w z j)
    (e : along t f g h = data K M μ U V A s)
    (line : ∀ x, A+(x-q)*s ≤ V x) :
    Test K M μ j U V (q+avg t u w) (avg t u w+avg t v z) := by
  apply Sides.test _ line
  intro l hl
  have p := bound v₀ v₁ v₂ w₀ w₁ w₂ lo hi r hl
  rw [e] at p
  simp only [excess,data] at p
  linarith only [p]

end
end Prophet58.Support.Curve
