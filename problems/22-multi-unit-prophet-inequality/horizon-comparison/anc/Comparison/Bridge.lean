import Comparison.Surface
import Comparison.Block

/-! A common tangent position gives a test for a whole interval of
selection budgets. Unlike in a fixed shift, the pass position can
move too. The intervals on the pass side must still cover every
reachable point. -/
namespace Prophet58.Support
open Channel Set
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

def blend (t a b : ℝ) := (1-t)*a+t*b

def weighted (l k u t a b : ℝ) := ((1-t)*l*a+t*u*b)/k

section
variable {K L H t a b m M g μ₀ μ₁ A s x q h h₀ h₁ u v u₀ u₁ v₀ v₁ : ℝ}
    {U V : ℝ → ℝ} {j : ℕ}

theorem blend_const (t a : ℝ) : blend t a a = a := by unfold blend; ring

theorem blend_mono (lo : 0 ≤ t) (hi : t ≤ 1) (h : a ≤ u) (g : b ≤ v) :
    blend t a b ≤ blend t u v :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left g lo)

theorem weighted_mix (hk : 0 < K) (l : 0 ≤ L) (h : 0 ≤ H)
    (lo : 0 ≤ t) (hi : t ≤ 1) (e : K=blend t L H) :
    ∃ r : ℝ, r ∈ Icc (0:ℝ) 1 ∧ ∀ a b, weighted L K H t a b=blend r a b := by
  have n := mul_nonneg (sub_nonneg.mpr hi) l
  unfold blend at e
  refine ⟨t*H/K,⟨div_nonneg (mul_nonneg lo h) hk.le,
     (div_le_one hk).mpr (by linarith only [n,e])⟩,fun a b => ?_⟩
  unfold weighted blend
  have s0 : 1-t*H/K=(1-t)*L/K := by
    calc
      _ = K/K-t*H/K := by rw [div_self hk.ne']
      _ = _ := by rw [← sub_div,show K-t*H=(1-t)*L by linarith only [e]]
  rw [s0, div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]

theorem joint_step (a0 : Supported U) (a1 : Supported V)
    (l : 0 ≤ L) (h0 : 0 ≤ H) (kp : 0 < K)
    (mp : 0 < m) (big : m ≤ M)
    (lo : 0 ≤ t) (hi : t ≤ 1) (ks : K=blend t L H)
    (right : blend t h₀ h₁*g ≤ blend t u₀ u₁)
    (left : weighted L K H t a b*g ≤ weighted L K H t v₀ v₁)
    (hx : x=q+blend t u₀ u₁)
    (hh : h=blend t h₀ h₁+weighted L K H t a b)
    (line : ∀ y, A+(y-q)*s ≤ V y)
    (f : Sides L m μ₀ j U V q u₀ v₀ A s)
    (r : Sides H m μ₁ j U V q u₁ v₁ A s) :
    ∃ z, h*g ≤ z ∧ Test K M (blend t μ₀ μ₁) j U V x z := by
  have w := Sides.mix (u:=blend t u₀ u₁) (v:=weighted L K H t v₀ v₁) a0 a1
    l h0 mp.le mp.le lo hi ks (by ring : m=(1-t)*m+t*m)
    (by unfold blend;ring) (mul_div_cancel₀ _ kp.ne') rfl f r
  rw [hx]
  refine ⟨blend t u₀ u₁+weighted L K H t v₀ v₁,?_,A+blend t u₀ u₁*s,s,?_,?_⟩
  · rw [hh,add_mul]
    exact add_le_add right left
  · intro y
    linarith only [line y]
  exact At.rise mp big w.atPoint

theorem shifts (hk : 0 < K) (l : 0 ≤ L) (h : 0 ≤ H)
    (lo : 0 ≤ t) (hi : t ≤ 1) (e : K=blend t L H)
    (u0 : h₀*g ≤ u₀) (u1 : h₁*g ≤ u₁) (v0 : a*g ≤ v₀) (v1 : b*g ≤ v₁) :
    blend t h₀ h₁*g ≤ blend t u₀ u₁ ∧
    weighted L K H t a b*g ≤ weighted L K H t v₀ v₁ := by
  obtain ⟨r,hr,mix0⟩ := weighted_mix hk l h lo hi e
  rw [mix0,mix0]
  constructor
  · convert blend_mono lo hi u0 u1 using 1
    unfold blend
    ring
  · convert blend_mono hr.1 hr.2 v0 v1 using 1
    unfold blend
    ring

end

namespace TestBlock
variable {s : TestBlock} {b : Band} {w : Tariffs} {a v i K M : ℕ}

def arm (s : TestBlock) := -s.right.val s.c
def otherArm (s : TestBlock) := s.left.val s.c

theorem side_by_side (ha : b.shape a = true) (hv : b.shape v = true)
    (hr : 1 ≤ b.R) (hw : w.valid = true) (ok : s.valid w b a v K M = true)
    (hi : i < s.n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let q := (s.idx b i:ℝ)+t
    Sides K M (w.amount b) w.deg (heightAt (b.profile a)) (heightAt (b.profile v))
      q s.arm s.otherArm (heightAt (b.profile v) q) (slopeAt (b.profile v) q) := by
  have e := atPoint ha hv hr hw ok hi ht
  dsimp only
  intro l hl
  have y := e l hl
  have z (q r d : ℝ) : q-r-(d-r)=q-d := by ring
  rw [z] at y
  unfold arm otherArm
  rw [← sub_eq_add_neg]
  linarith only [y]

end TestBlock
end
end Prophet58.Support

