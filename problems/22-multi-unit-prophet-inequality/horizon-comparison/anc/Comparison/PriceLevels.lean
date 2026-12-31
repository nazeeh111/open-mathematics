import Comparison.Increment

/-!
A local estimate with bounded coordinates. The two tests on a support
line need only cover opposite sides of the parent level. The certificate
may cap every level value by the number of passes times the level.
-/
namespace Prophet58.Encounter
open Set
noncomputable section
set_option maxHeartbeats 2600000

def cut (b : ℕ) (V : ℝ → ℝ) (x : ℝ) := min ((b:ℝ)*x) (V x)

def upper (m b : ℕ) (U V : ℝ → ℝ) (y p fee : ℝ) :=
  ∃ d ∈ Icc (0:ℝ) 1, ∃ A R : ℝ,
    (∀ x ∈ Icc 0 y, cut (b+1) V x + ((b:ℝ)+1-takeMass m d)*(y-x) ≤ V y + A) ∧
    (∀ z ∈ Icc y 1, cut b U z + (passMass m d-b)*(z-y) ≤ U y + R) ∧
    p*A + (1-p)*R ≤ (1-p)*(V y-U y) + fee

theorem linear (m b : ℕ) {x y z p : ℝ} (U V : ℝ → ℝ)
    (l : 0 ≤ p) (r : p ≤ 1) (u : 0 ≤ y) :
    localCost m b p x y z 0 + mix p (cut (b+1) V x) (cut b U z)
      ≤ ((b:ℝ)+1)*y := by
  have w := mix_mono l r (min_le_left (((b+1:ℕ):ℝ)*x) (V x))
    (min_le_left ((b:ℝ)*z) (U z))
  unfold localCost cut
  refine (add_le_add le_rfl w).trans ?_
  simp only [takeMass, passMass, zero_pow (by omega : m+1 ≠ 0),
    zero_pow (by omega : m+2 ≠ 0), mul_zero, Nat.cast_succ, mix]
  linarith only [mul_nonneg (sub_nonneg.mpr r) u]

variable {m b : ℕ} {x y z p c : ℝ} {U V : ℝ → ℝ}

theorem upper.step (a : upper m b U V y p c) (l : 0 ≤ p) (r : p ≤ 1)
    (u : x ∈ Icc 0 y) (v : z ∈ Icc y 1) :
    ∃ d ∈ Icc (0:ℝ) 1,
      localCost m b p x y z d + mix p (cut (b+1) V x) (cut b U z) ≤ V y + c := by
  obtain ⟨d,hd,A,R,t,f,g⟩ := a
  refine ⟨d,hd,?_⟩
  have h := mix_mono l r (t x u) (f z v)
  unfold mix at h
  unfold localCost mix
  linarith only [h,g]

theorem compact {V : ℕ → ℝ → ℝ} {fee : ℝ → ℝ} (cap : ℝ)
    (l : ∀ b, 0 ≤ V b 0)
    (r : 0 ≤ V 0 1)
    (q : ∀ p, 0 < p → p ≤ cap → 0 ≤ fee p)
    (step : ∀ b, b < m+2 → ∀ y ∈ Icc (0:ℝ) 1, V (b+1) y < ((b:ℝ)+1)*y →
      ∀ p, 0 < p → p ≤ cap → p < 1 → upper m b (V b) (V (b+1)) y p (fee p)) :
    Barrier m cap fee (fun _ b => cut b (V b)) := by
  refine ⟨?_,?_,?_⟩
  · intro b
    exact le_min (by simp) (l b)
  · intro j
    exact le_min (by simp) r
  intro j b h p pl pu po x y z a g i e
  change ∃ d ∈ Icc (0:ℝ) 1, localCost m b p x y z d +
    mix p (cut (b+1) (V (b+1)) x) (cut b (V b) z) ≤ cut (b+1) (V (b+1)) y + fee p
  by_cases hy : V (b+1) y < ((b:ℝ)+1)*y
  · have eq : cut (b+1) (V (b+1)) y = V (b+1) y := by
      rw [cut,Nat.cast_succ,min_eq_right hy.le]
    rw [eq]
    exact (step b h y ⟨a.trans g,i.trans e⟩ hy p pl pu po).step pl.le po.le ⟨a,g⟩ ⟨i,e⟩
  have eq : cut (b+1) (V (b+1)) y = ((b:ℝ)+1)*y := by
    rw [cut,Nat.cast_succ,min_eq_left (le_of_not_gt hy)]
  refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
  rw [eq]
  exact (linear m b _ _ pl.le po.le (a.trans g)).trans (le_add_of_nonneg_right (q p pl pu))

/-- One scalar square certifies an entire half of the level interval.
Here J and K give a local upper line for the reciprocal curvature
of a concave profile. This form uses no division. -/
def curve (V : ℝ → ℝ) (y slope J K : ℝ) (s : Set ℝ) :=
  ∀ x ∈ s, 0 < J+K*(x-y)/3 ∧
    (x-y)^2 ≤ 2*(J+K*(x-y)/3)*(V y+slope*(x-y)-V x)

theorem curve.line {s : Set ℝ} {slope J K t : ℝ}
    (h : curve V y slope J K s) (e : x ∈ s) :
    V x ≤ V y + (slope+t+K*t^2/6)*(x-y) + J*t^2/2 := by
  obtain ⟨p,r⟩ := h x e
  apply le_of_mul_le_mul_left _ p
  linarith only [r,sq_nonneg (x-y+(J+K*(x-y)/3)*t)]

theorem curved {l r A B L R u v d : ℝ}
    (a : curve V y l A L (Icc 0 y)) (e : curve U y r B R (Icc y 1))
    (t : d ∈ Icc (0:ℝ) 1)
    (f : (b:ℝ)+1-takeMass m d ≤ l-u+L*u^2/6)
    (g : r+v+R*v^2/6 ≤ (b:ℝ)-passMass m d)
    (bill : p*(A*u^2/2)+(1-p)*(B*v^2/2) ≤ (1-p)*(V y-U y)+c) :
    upper m b U V y p c := by
  refine ⟨d,t,_,_,?_,?_,bill⟩
  · intro x hx
    have w := a.line (t:=-u) hx
    refine (add_le_add (min_le_right _ _) le_rfl).trans ?_
    linarith only [w, mul_le_mul_of_nonneg_right f (sub_nonneg.mpr hx.2)]
  intro z hz
  have w := e.line (t:=v) hz
  refine (add_le_add (min_le_right _ _) le_rfl).trans ?_
  linarith only [w, mul_le_mul_of_nonneg_right g (sub_nonneg.mpr hz.1)]

#print axioms compact
#print axioms curved
end
end Prophet58.Encounter
