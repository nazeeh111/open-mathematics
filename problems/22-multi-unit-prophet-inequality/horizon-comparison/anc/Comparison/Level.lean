import Comparison.Param

/-! A positive combination of convex profiles retains its supporting
lines. A block of H steps uses the same three profiles throughout. -/
namespace Prophet58.Support.Curve
noncomputable section
open Set
set_option maxHeartbeats 1900000
set_option maxRecDepth 5600

structure Level where
  height : ℝ → ℝ
  slope : ℝ → ℝ

namespace Level

def affine (t : ℝ) (a b : Level) : Level :=
  ⟨fun x => avg t (a.height x) (b.height x),fun x => avg t (a.slope x) (b.slope x)⟩

def path (t : ℝ) (a b c : Level) : Level :=
  affine t (affine t a b) (affine t b c)

def Good (a : Level) := ∀ x y, a.height x + (y-x)*a.slope x ≤ a.height y

variable {a b c : Level} {t x r : ℝ}

theorem Good.support (h : Good a) : Supported a.height := fun x => ⟨a.slope x,h x⟩

theorem Good.affine (ha : Good a) (hb : Good b) (ht : t ∈ Icc (0:ℝ) 1) :
    Good (affine t a b) := by
  intro x y
  have g := avg_le ht.1 ht.2 (ha x y) (hb x y)
  simp only [Level.affine,avg] at g ⊢
  linarith only [g]

theorem Good.path (ha : Good a) (hb : Good b) (hc : Good c)
    (ht : t ∈ Icc (0:ℝ) 1) : Good (path t a b c) :=
  (ha.affine hb ht).affine (hb.affine hc ht) ht

theorem zero (a b c : Level) : path 0 a b c = a := by
  simp [path,affine,avg]

theorem one (a b c : Level) : path 1 a b c = c := by
  simp [path,affine,avg]

theorem prior (a b c : Level) (r t : ℝ) :
    path t a (affine (1-r) a b) (path (1-r) a b c) =
      path ((1-r)*t) a b c := by
  simp only [path,affine,avg]
  congr 1 <;> funext y <;> ring

theorem later (a b c : Level) (r t : ℝ) :
    path t (path r a b c) (affine r b c) c =
      path (r+(1-r)*t) a b c := by
  simp only [path,affine,avg]
  congr 1 <;> funext y <;> ring

def pair (K M μ q : ℝ) (a b : Level) :=
  data K M μ a.height b.height (b.height q) (b.slope q)

theorem split (K M μ q t r : ℝ) (a b c : Level) :
    along t (pair K M μ q a (path r a b c))
      (pair K M μ q (affine (1-r) a b) (affine r b c))
      (pair K M μ q (path (1-r) a b c) c) =
      pair K M μ q (path ((1-r)*t) a b c) (path (r+(1-r)*t) a b c) := by
  rw [← prior,← later]
  simp only [along,pair,data,path,affine,quad,avg]
  congr 1 <;> (try funext y) <;> ring

theorem sweep {K M μ q u v w z : ℝ} {j : ℕ}
    (hk : 0 ≤ K) (hm : 0 ≤ M) (ha : Good a) (hb : Good b) (hc : Good c)
    (ht : t ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (f : Four (pair K M μ q a (path r a b c))
      (pair K M μ q (affine (1-r) a b) (affine r b c))
      (pair K M μ q (path (1-r) a b c) c) q u v w z j) :
    Test K M μ j (path ((1-r)*t) a b c).height
      (path (r+(1-r)*t) a b c).height (q+avg t u w) (avg t u w+avg t v z) := by
  have x : 1-r ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
  refine Curve.test ?_ ?_ ?_ ?_ ?_ ?_ ht.1 ht.2 f (split K M μ q t r a b c) ?_
  · exact Panel.multiple hm ha.support
  · exact Panel.multiple hm (ha.affine hb x).support
  · exact Panel.multiple hm (ha.path hb hc x).support
  · exact Panel.multiple hk (ha.path hb hc hr).support
  · exact Panel.multiple hk (hb.affine hc hr).support
  · exact Panel.multiple hk hc.support
  have hy : r+(1-r)*t ∈ Icc (0:ℝ) 1 :=
    ⟨add_nonneg hr.1 (mul_nonneg x.1 ht.1),by
      linarith only [mul_le_of_le_one_right x.1 ht.2]⟩
  exact (ha.path hb hc hy) q

end Level
end
end Prophet58.Support.Curve
