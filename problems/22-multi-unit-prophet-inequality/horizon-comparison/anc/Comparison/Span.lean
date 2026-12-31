import Comparison.Products

/-! Integer arithmetic for a block of r+1 steps. The start, middle
and end profiles are packed only once. The weights below are the
quadratic Bernstein weights after clearing (r+1)^2. -/
namespace Prophet58.Support
open Set Channel Curve Curve.Level Products

structure Span where
  K : ℕ
  M : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

namespace Span

def shapes (z : Span) (b : Band) : Bool :=
  b.shape z.a && b.shape z.b && b.shape z.c
def D (z : Span) := (z.r+1)^2

def first (z : Span) (s : TestBlock) : Products :=
  let c := block z.K z.M z.a
  plus (plus (Products.scale (z.r^2) (c z.a s)) (Products.scale (2*z.r) (c z.b s))) (c z.c s)

def center (z : Span) (s : TestBlock) : Products :=
  plus (Products.scale (z.r+1) (block z.K z.M z.a z.c s))
    (Products.scale (z.r*(z.r+1)) (block z.K z.M z.b z.b s))

def last (z : Span) (s : TestBlock) : Products :=
  plus (plus (block z.K z.M z.a z.c s) (Products.scale (2*z.r) (block z.K z.M z.b z.c s)))
    (Products.scale (z.r^2) (block z.K z.M z.c z.c s))

noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 4900
variable {z : Span} {s : TestBlock} {b : Band} {K M i : ℕ} {t l : ℝ}

def A (z : Span) (b : Band) := level b z.a
def B (z : Span) (b : Band) := level b z.b
def C (z : Span) (b : Band) := level b z.c
def step (z : Span) := 1/((z.r:ℝ)+1)

theorem path_left (K M : ℕ) (b : Band) (s : TestBlock) (r : ℝ)
    (a p c : Level) (i : ℕ) (t l : ℝ) (h : 0 < r+1) :
    r^2 * Products.move K M b s a a i t l + 2*r * Products.move K M b s a p i t l +
      Products.move K M b s a c i t l =
    (r+1)^2 * Products.move K M b s a (path (1/(r+1)) a p c) i t l := by
  simp only [Products.move,pair,Curve.excess,data,path,Level.affine,avg]
  field_simp
  ring

theorem path_middle (K M : ℕ) (b : Band) (s : TestBlock) (r : ℝ)
    (a p c : Level) (i : ℕ) (t l : ℝ) (h : 0 < r+1) :
    (r+1) * Products.move K M b s a c i t l + r*(r+1) * Products.move K M b s p p i t l =
    (r+1)^2 * Products.move K M b s (Level.affine (1-1/(r+1)) a p)
      (Level.affine (1/(r+1)) p c) i t l := by
  simp only [Products.move,pair,Curve.excess,data,Level.affine,avg]
  field_simp
  ring

theorem path_right (K M : ℕ) (b : Band) (s : TestBlock) (r : ℝ)
    (a p c : Level) (i : ℕ) (t l : ℝ) (h : 0 < r+1) :
    Products.move K M b s a c i t l + 2*r * Products.move K M b s p c i t l +
      r^2 * Products.move K M b s c c i t l =
    (r+1)^2 * Products.move K M b s (path (1-1/(r+1)) a p c) c i t l := by
  simp only [Products.move,pair,Curve.excess,data,path,Level.affine,avg]
  field_simp
  ring

theorem start_ok (h : z.shapes b = true) (p : area b s = true) :
    Models s.n (z.first s) (fun i t l => (z.D:ℝ) *
      Products.move z.K z.M b s (z.A b) (path z.step (z.A b) (z.B b) (z.C b)) i t l) := by
  simp only [shapes,Bool.and_eq_true] at h
  obtain ⟨⟨a,m⟩,c⟩ := h
  refine ((((block_ok z.K z.M p a a).mul (z.r^2)).add
    ((block_ok z.K z.M p a m).mul (2*z.r))).add (block_ok z.K z.M p a c)).rewrite ?_
  intro i t l
  simp only [D,step,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  exact path_left _ _ _ _ _ _ _ _ _ _ _ (by positivity)

theorem mid_ok (h : z.shapes b = true) (p : area b s = true) :
    Models s.n (z.center s) (fun i t l => (z.D:ℝ) *
      Products.move z.K z.M b s (Level.affine (1-z.step) (z.A b) (z.B b))
        (Level.affine z.step (z.B b) (z.C b)) i t l) := by
  simp only [shapes,Bool.and_eq_true] at h
  obtain ⟨⟨a,m⟩,c⟩ := h
  refine (((block_ok z.K z.M p a c).mul (z.r+1)).add
    ((block_ok z.K z.M p m m).mul (z.r*(z.r+1)))).rewrite ?_
  intro i t l
  simp only [D,step,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact path_middle _ _ _ _ _ _ _ _ _ _ _ (by positivity)

theorem stop_ok (h : z.shapes b = true) (p : area b s = true) :
    Models s.n (z.last s) (fun i t l => (z.D:ℝ) *
      Products.move z.K z.M b s (path (1-z.step) (z.A b) (z.B b) (z.C b)) (z.C b) i t l) := by
  simp only [shapes,Bool.and_eq_true] at h
  obtain ⟨⟨a,m⟩,c⟩ := h
  refine (((block_ok z.K z.M p a c).add ((block_ok z.K z.M p m c).mul (2*z.r))).add
    ((block_ok z.K z.M p c c).mul (z.r^2))).rewrite ?_
  intro i t l
  simp only [D,step,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  exact path_right _ _ _ _ _ _ _ _ _ _ _ (by positivity)

end
end Span
end Prophet58.Support

