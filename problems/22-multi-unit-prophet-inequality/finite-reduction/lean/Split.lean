import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Finite probability and coverage algebra for the beta splitting argument.
All visit masses in the coverage calculation are multiplied by M.
The tree records the two realized conditional split parameters v and z,
where the application uses z = (M-1) v^(M/(M-1)). Clipping is automatic.
-/

namespace Prophet58.Split
noncomputable section

def mix (a s r : ℝ) : ℝ := a*s + (1-a)*r
def layer (q s r : ℝ) : ℝ := min s (q*(s+r))
def request (M a v z : ℝ) : ℝ := M*v + (1-a)*(1+z-M*v)

theorem min_add (x y s t : ℝ) :
    min x y + min s t ≤ min (x+s) (y+t) := by
  exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    (add_le_add (min_le_right _ _) (min_le_right _ _))

theorem combine (q s r u v : ℝ) :
    layer q s r + layer q u v ≤ layer q (s+u) (r+v) := by
  unfold layer
  rw [show q*(s+u+(r+v)) = q*(s+r)+q*(u+v) by ring]
  exact min_add _ _ _ _

theorem rows (M a v z : ℝ) :
    (M*a*v + (1-a)*z + (1-a) = request M a v z) ∧
    (M*a*(1-v) + (1-a)*(M-1-z) = M-request M a v z) ∧
    (M*a*v + M*a*(1-v) = M*a) ∧
    ((1-a)*z + (1-a)*(M-1-z) + (1-a) = M*(1-a)) := by
  unfold request
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem posterior (M a v z : ℝ) :
    M*a*v = a*(M*v) ∧
    mix a (M*v) z = request M a v z - (1-a) := by
  unfold request mix
  constructor <;> ring

theorem selection (M a v z b : ℝ) :
    (M*v-b) - (request M a v z-b) = (1+z-M*v)*(a-1) := by
  unfold request
  ring

theorem rejection (M a v z b : ℝ) :
    (z-(b-1)) - (request M a v z-b) = (1+z-M*v)*a := by
  unfold request
  ring

theorem martingale (M a v z b : ℝ) :
    mix a (M*v-b) (z-(b-1)) = request M a v z - b := by
  unfold request mix
  ring

theorem mix_mono {a u v s t : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (h : u ≤ s) (k : v ≤ t) : mix a u v ≤ mix a s t := by
  exact add_le_add (mul_le_mul_of_nonneg_left h ha)
    (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hb))

def splitLayer (q M a v z : ℝ) : ℝ :=
  layer q (M*a*v) ((1-a)*z) +
    layer q (M*a*(1-v)) ((1-a)*(M-1-z))

theorem clipped (M a q y : ℝ) (hq : 0 ≤ q) (hy : y ≤ 1-a) :
    splitLayer q M a 0 0 ≤ layer q (M*a) (M*(1-a)-y) := by
  simp only [splitLayer, layer, mul_zero, sub_zero, mul_one, zero_add, min_self]
  apply min_le_min_left
  apply mul_le_mul_of_nonneg_left _ hq
  linarith

inductive Policy where
  | exhausted
  | forced (length credit : ℝ)
  | visit (a v z : ℝ) (sel rej : Policy)

def legal : Policy → Prop
  | .exhausted | .forced .. => True
  | .visit a _ _ s r => 0 ≤ a ∧ a ≤ 1 ∧ legal s ∧ legal r

/-- Compatibility of the supplied split parameters with the incoming mass.
The coverage inequality below is algebraic even without compatibility. -/
def compatible (M y : ℝ) : Policy → Prop
  | .exhausted | .forced .. => True
  | .visit a v z s r =>
    if y < 1-a then compatible M 0 s ∧ compatible M 0 r
    else y = request M a v z ∧ 0 ≤ v ∧ v ≤ 1 ∧ 0 ≤ z ∧ z ≤ M-1 ∧
      compatible M (M*v) s ∧ compatible M z r

def credit : Policy → ℝ
  | .exhausted => 0
  | .forced _ c => c
  | .visit a _ _ s r => mix a (credit s) (credit r)

def cost (M y : ℝ) : Policy → ℝ
  | .exhausted => 0
  | .forced .. => y
  | .visit a v z s r =>
    if y < 1-a then mix a (cost M 0 s) (cost M 0 r)
    else mix a (cost M (M*v) s) (cost M z r)

/-- Upper estimate for the target coverage after integrating the minima
separately on the two parts of the split. -/
def target (M q y : ℝ) : Policy → ℝ
  | .exhausted => 0
  | .forced j c => q*(M*j-c)
  | .visit a v z s r =>
    if y < 1-a then splitLayer q M a 0 0 + mix a (target M q 0 s) (target M q 0 r)
    else splitLayer q M a v z + mix a (target M q (M*v) s) (target M q z r)

def short (M q y : ℝ) : Policy → ℝ
  | .exhausted => 0
  | .forced j _ => q*(M*j-y)
  | .visit a v z s r =>
    if y < 1-a then layer q (M*a) (M*(1-a)-y) + mix a (short M q 0 s) (short M q 0 r)
    else splitLayer q M a v z + mix a (short M q (M*v) s) (short M q z r)

theorem balance (q a s r c d u v : ℝ) :
    mix a (s+q*(c-u)) (r+q*(d-v)) =
    mix a s r + q*(mix a c d-mix a u v) := by
  unfold mix
  ring

theorem coverage (M q : ℝ) (hq : 0 ≤ q) (t : Policy) (ht : legal t) (y : ℝ) :
    target M q y t + q*(credit t - cost M y t) ≤ short M q y t := by
  induction t generalizing y with
  | exhausted => simp [target, credit, cost, short]
  | forced j c =>
    simp only [target, credit, cost, short]
    exact le_of_eq (by ring)
  | visit a v z s r hs hr =>
    obtain ⟨ha,hb,h1,h2⟩ := ht
    simp only [target, credit, cost, short]
    split
    · next h =>
      rw [add_assoc, ← balance]
      exact add_le_add (clipped M a q y hq h.le) (mix_mono ha hb (hs h1 0) (hr h2 0))
    · rw [add_assoc, ← balance]
      exact add_le_add le_rfl (mix_mono ha hb (hs h1 (M*v)) (hr h2 z))

theorem transfer (M n q r B : ℝ) (hn : 0 ≤ n) (hq : 0 ≤ q) (t : Policy) (ht : legal t)
    (htarget : M*(r*B) ≤ target M q M t) (hB : B ≤ n*q)
    (hcost : cost M M t ≤ credit t) :
    M*n*(r*B) + (credit t - cost M M t)*B ≤ n*short M q M t
    := by
  have hc := mul_le_mul_of_nonneg_left (coverage M q hq t ht M) hn
  have hu := mul_le_mul_of_nonneg_left htarget hn
  have hd := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hcost)
  linarith only [hc,hu,hd]

theorem dual (x s r a h hs hr : ℝ) (hh : 0 ≤ h) (hx : x ≤ mix a s r) :
    a*(-s)*(h-hs) + (1-a)*r*(hr-h) ≤ mix a (s*hs) (r*hr) - x*h := by
  have f := mul_le_mul_of_nonneg_right hx hh
  unfold mix at *
  linarith only [f]

theorem mixed (a g h : ℝ) :
    mix a ((1-a)*g*(h*g*(a-1))) ((1-a*g)*(h*g*a)) =
    h*g*a*(1-a)*(1-g) := by
  unfold mix
  ring

theorem cubic (a g h : ℝ) :
    mix a ((h*g*(a-1))^3) ((h*g*a)^3) = h^3*g^3*a*(1-a)*(2*a-1) := by
  unfold mix
  ring

theorem interpolation (s a z slope B F lo hi price : ℝ)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hsa : s*a ≤ 1)
    (hb : B ≤ z*slope) (hf : F ≤ lo) (hh : 0 ≤ hi)
    (hp : a*B-F ≤ price) (hc : 0 ≤ price) :
    a*B - s*a^2*z*slope - (1-s*a)*lo - s*a*hi ≤ price := by
  have w := sub_nonneg.mpr hsa
  have h1 := mul_le_mul_of_nonneg_left hb (mul_nonneg hs (sq_nonneg a))
  have h2 := mul_le_mul_of_nonneg_left hf w
  have h3 := mul_nonneg (mul_nonneg hs ha) hh
  have h4 := mul_le_mul_of_nonneg_left hp w
  have h5 := mul_nonneg (mul_nonneg hs ha) hc
  linarith only [h1,h2,h3,h4,h5]

end
end Prophet58.Split

#print axioms Prophet58.Split.min_add
#print axioms Prophet58.Split.combine
#print axioms Prophet58.Split.rows
#print axioms Prophet58.Split.posterior
#print axioms Prophet58.Split.selection
#print axioms Prophet58.Split.rejection
#print axioms Prophet58.Split.martingale
#print axioms Prophet58.Split.mix_mono
#print axioms Prophet58.Split.clipped
#print axioms Prophet58.Split.balance
#print axioms Prophet58.Split.coverage
#print axioms Prophet58.Split.transfer
#print axioms Prophet58.Split.dual
#print axioms Prophet58.Split.mixed
#print axioms Prophet58.Split.cubic
#print axioms Prophet58.Split.interpolation
