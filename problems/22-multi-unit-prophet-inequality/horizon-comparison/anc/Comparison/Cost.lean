import Comparison.Span

/-! Four checks certify any number of consecutive steps over a whole
interval of tangent positions. -/
namespace Prophet58.Support

open Channel Set Curve Curve.Level Products

structure Track where
  c : ℕ
  n : ℕ
  u : Shift
  v : Shift
  w : Shift
  z : Shift

namespace Track

def start (s : Track) : TestBlock := ⟨s.c,s.n,s.u,s.v⟩
def finish (s : Track) : TestBlock := ⟨s.c,s.n,s.w,s.z⟩

def paid (s : Track) (z : Span) (b : Band) (w : Tariffs) : Bool :=
  area b s.start && area b s.finish &&
  Products.check s.n z.D b w (z.first s.start) &&
  Products.check s.n (3*z.D) b w
    (plus (z.first s.finish) (Products.scale 2 (z.center s.start))) &&
  Products.check s.n (3*z.D) b w
    (plus (Products.scale 2 (z.center s.finish)) (z.last s.start)) &&
  Products.check s.n z.D b w (z.last s.finish)

noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 1450
attribute [local irreducible] Products.check Products.area

variable {s : Track} {b : Band} {w : Tariffs} {z : Span} {i : ℕ} {t l r : ℝ}

theorem direction (a : b.shape i = true) : (level b i).Good :=
  fun x y => (Band.convex a).support x y

private theorem single {a b D y : ℝ} (p : 0 < D) (f : D*a ≤ D*b*y) :
    a ≤ b*y := by
  rw [mul_assoc] at f
  exact le_of_mul_le_mul_left f p

private theorem doubleLeft {a b D y x : ℝ} (p : 0 < D)
    (f : D*a + 2*(D*b) ≤ 3*D*x*y) :
    a+2*b ≤ (x+2*x)*y := by
  apply le_of_mul_le_mul_left _ p
  linarith only [f]

private theorem doubleRight {a b D y x : ℝ} (p : 0 < D)
    (f : 2*(D*a) + D*b ≤ 3*D*x*y) :
    2*a+b ≤ (2*x+x)*y := by
  apply le_of_mul_le_mul_left _ p
  linarith only [f]

theorem four (a : z.shapes b = true) (v : w.valid = true)
    (h : 0 < b.R) (p : s.paid z b w = true) (hi : i < s.n) (ht : t ∈ Icc (0:ℝ) 1) :
    let q := Ordinates.position b s.c i t
    Four (pair z.K z.M (w.amount b) q (z.A b) (path z.step (z.A b) (z.B b) (z.C b)))
      (pair z.K z.M (w.amount b) q (Level.affine (1-z.step) (z.A b) (z.B b))
        (Level.affine z.step (z.B b) (z.C b)))
      (pair z.K z.M (w.amount b) q (path (1-z.step) (z.A b) (z.B b) (z.C b)) (z.C b))
      q (-s.u.val s.c) (s.v.val s.c) (-s.w.val s.c) (s.z.val s.c) w.deg := by
  intro q l hl
  simp only [paid,Bool.and_eq_true] at p
  obtain ⟨⟨⟨⟨⟨u,g⟩,p₀⟩,p₁⟩,p₂⟩,p₃⟩ := p
  have d : 0 < z.D := by unfold Span.D; positivity
  have e : 0 < 3*z.D := by positivity
  have r := (Span.start_ok (s:=s.start) a u).bound v h d p₀ hi ht hl
  have s₁ := ((Span.start_ok (s:=s.finish) a g).add ((Span.mid_ok (s:=s.start) a u).mul 2)).bound v h e p₁ hi ht hl
  have s₂ := (((Span.mid_ok (s:=s.finish) a g).mul 2).add (Span.stop_ok (s:=s.start) a u)).bound v h e p₂ hi ht hl
  have s₃ := (Span.stop_ok (s:=s.finish) a g).bound v h d p₃ hi ht hl
  have dp : (0:ℝ) < z.D := Nat.cast_pos.mpr d
  simp only [Nat.cast_ofNat,Nat.cast_mul] at s₁ s₂
  have f₀ := single dp r
  have f₁ := doubleLeft dp s₁
  have f₂ := doubleRight dp s₂
  have f₃ := single dp s₃
  exact ⟨f₀,f₁,f₂,f₃⟩

def right (s : Track) (r : ℝ) := avg r (-s.u.val s.c) (-s.w.val s.c)
def left (s : Track) (r : ℝ) := avg r (s.v.val s.c) (s.z.val s.c)

theorem test (a : z.shapes b = true) (v : w.valid = true)
    (h : 0 < b.R) (p : s.paid z b w = true) (hi : i < s.n)
    (ht : t ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    Test z.K z.M (w.amount b) w.deg
      (path ((1-z.step)*r) (z.A b) (z.B b) (z.C b)).height
      (path (z.step+(1-z.step)*r) (z.A b) (z.B b) (z.C b)).height
      (Ordinates.position b s.c i t + s.right r) (s.right r + s.left r) := by
  have f := four a v h p hi ht
  simp only [Span.shapes,Bool.and_eq_true] at a
  have d : z.step ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold Span.step; positivity,by
      unfold Span.step
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))⟩
  exact Level.sweep (K:=(z.K:ℝ)) (M:=(z.M:ℝ)) (a:=z.A b) (b:=z.B b) (c:=z.C b) (by positivity) (by positivity) (direction a.1.1)
    (direction a.1.2) (direction a.2) hr d f

end
end Track
end Prophet58.Support

