import Comparison.Curve

/-! Interpolation in reciprocal pass budget. Divide the cost comparison
by the number of passes. The coefficient of the first profile is now
one. The second profile is multiplied by K/M, producing a quadratic.
A single mixed profile suffices for both intermediate tests. -/
namespace Prophet58.Support.Curve
noncomputable section
open Real

set_option maxHeartbeats 2100000
set_option maxRecDepth 6400

structure Panel where
  U : ℝ → ℝ
  V : ℝ → ℝ
  A : ℝ
  s : ℝ
  k : ℝ
  fee : ℝ

namespace Panel

def blend (t : ℝ) (f g : Panel) : Panel :=
  ⟨fun x => avg t (f.U x) (g.U x),fun x => avg t (f.V x) (g.V x),
    avg t f.A g.A,avg t f.s g.s,avg t f.k g.k,avg t f.fee g.fee⟩

def endpoint (f : Panel) := data f.k 1 f.fee f.U f.V f.A f.s

def middle (f g : Panel) : Frame :=
  ⟨fun x => (f.U x + g.U x)/2,
    fun x => (f.k*g.V x + g.k*f.V x)/2,
    (f.A+g.A)/2,(f.s+g.s)/2,(f.k*g.A+g.k*f.A)/2,(f.k*g.s+g.k*f.s)/2,
    (f.fee+g.fee)/2⟩

structure Good (q : ℝ) (f : Panel) : Prop where
  rate : 0 ≤ f.k
  u : Supported f.U
  v : Supported f.V
  line : ∀ x, f.A+(x-q)*f.s ≤ f.V x

variable {f g : Panel} {q t l u v w z K M μ : ℝ} {j : ℕ}

theorem weight {A B : ℝ → ℝ} {a b : ℝ}
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (r : Supported A) (s : Supported B) :
    Supported fun x => (a*A x+b*B x)/2 := by
  intro x
  obtain ⟨d,h⟩ := r x
  obtain ⟨e,k⟩ := s x
  refine ⟨(a*d+b*e)/2,fun y => ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (h y) a0,mul_le_mul_of_nonneg_left (k y) b0]

theorem multiple {A : ℝ → ℝ} {a : ℝ}
    (a0 : 0 ≤ a) (r : Supported A) : Supported (fun x => a*A x) := by
  intro x
  obtain ⟨d,h⟩ := r x
  refine ⟨a*d,fun y => ?_⟩
  change a*A x + (y-x)*(a*d) ≤ a*A y
  rw [mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left (h y) a0

theorem controls :
    along t f.endpoint (middle f g) g.endpoint = (blend t f g).endpoint := by
  simp only [along,endpoint,blend,middle,data,quad,avg]
  congr 1 <;> (try funext x) <;> ring

theorem test (p : Good q f) (r : Good q g)
    (lo : 0 ≤ t) (hi : t ≤ 1)
    (a : Four f.endpoint (middle f g) g.endpoint q u v w z j)
    (mp : 0 < M) (eq : K=M*(blend t f g).k) (fee : μ=M*(blend t f g).fee) :
    Test K M μ j (blend t f g).U (blend t f g).V
      (q+avg t u w) (avg t u w+avg t v z) := by
  have um : Supported (middle f g).U := by
    simpa only [one_mul,middle] using weight (a:=1) (b:=1)
      (by norm_num) (by norm_num) p.u r.u
  have e : Sides (blend t f g).k 1 (blend t f g).fee j
      (blend t f g).U (blend t f g).V q (avg t u w) (avg t v z)
      (blend t f g).A (blend t f g).s := by
    intro l hl
    have b := bound (f:=f.endpoint) (g:=middle f g) (h:=g.endpoint) (multiple (show (0:ℝ) ≤ 1 by norm_num) p.u) um
      (multiple (show (0:ℝ) ≤ 1 by norm_num) r.u)
      (multiple p.rate p.v) (weight p.rate r.rate r.v p.v)
      (multiple r.rate r.v) lo hi a hl
    rw [controls] at b
    simp only [excess,endpoint,data] at b
    linarith only [b]
  have b := e.scale mp.le
  rw [mul_one,← eq,← fee] at b
  apply b.test
  intro x
  have y := avg_le lo hi (p.line x) (r.line x)
  simp only [blend,avg] at y ⊢
  linarith only [y]

end Panel
end
end Prophet58.Support.Curve
