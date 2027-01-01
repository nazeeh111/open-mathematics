import Comparison.RaceTime
import Comparison.OneSide

/-! A directional test and three affine bounds suffice at a point
of a pass profile. The tariff uses the full column mass Y, so it
is charged just once, including at the left endpoint. -/
namespace Prophet58.Race
open Set
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 6600

structure Ray (m : ℕ) (b Y d u v P R : ℝ) (F A B : ℝ → ℝ) : Prop where
  cap : v+b+1 ≤ (m:ℝ)+2
  direction : ∀ x ∈ Icc (0:ℝ) 1,
    x*v+((b+1)*x-b-x^(m+2)) ≤ (1-x)*d+x*u
  next : ∀ z ∈ Icc Y 1, B z ≤ A Y + v*(z-Y)-R
  first : ∀ z ∈ Icc 0 Y, A z ≤ A Y + d*(z-Y)
  second : ∀ z ∈ Icc 0 Y, A z ≤ A Y + u*(z-Y)+P
  cost : ∀ q ∈ Ioo (0:ℝ) 1, q*P ≤ (1-q)*(R+Y*F q)

variable {m L : ℕ} {F A B : ℝ → ℝ} {b t d u v : ℝ}

theorem guard (p : 0 < L) (h : L ≤ m+2) (tb : t*((m:ℝ)+2)=b+1)
    (e : Encounter.Wait.direction L t (1/((m:ℝ)+2)) 1 (u-v-d) (-d))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    x*v+((b+1)*x-b-x^(m+2)) ≤ (1-x)*d+x*u := by
  have g := e.price p h zero_le_one (M:=(m:ℝ)+2) rfl
    (mul_div_cancel₀ 1 (by positivity)) hx
  rw [← mul_assoc t, tb] at g
  linarith only [g]

theorem from_rays (f : Charge F)
    (e : ∀ y ∈ Icc (0:ℝ) 1, ∃ d u v P R, Ray m b y d u v P R F A B) :
    TestAt m b F A B := by
  intro p hp Y S Q q s l r a
  obtain ⟨d,u,v,P,R,h⟩ := e Y ⟨q.trans l,(le_add_of_nonneg_right s).trans r⟩
  have z := h.next (Y+S) ⟨le_add_of_nonneg_right s,r⟩
  have fl := f.positive _ hp
  have nn : 0 ≤ P := by
    have w := h.second Y ⟨q.trans l,le_rfl⟩
    simpa using w
  have bill := h.cost p hp
  have cover : 0 ≤ R+Y*F p :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hp.1.le nn).trans bill) (sub_pos.mpr hp.2)
  refine ⟨?_,?_⟩
  · linarith only [z,cover,mul_le_mul_of_nonneg_left h.cap s]
  intro x hx
  have cy : Y-Q ∈ Icc (0:ℝ) Y := ⟨sub_nonneg.mpr l,sub_le_self _ q⟩
  have v₁ := mul_le_mul_of_nonneg_left (h.first _ cy) (mul_nonneg s (sub_nonneg.mpr hx.2))
  have v₂ := mul_le_mul_of_nonneg_left (h.second _ cy) (mul_nonneg s hx.1)
  have v₃ := mul_le_mul_of_nonneg_left (h.direction x hx) (mul_nonneg s q)
  have v₄ := mul_le_mul_of_nonneg_left z (mul_nonneg hx.1 q)
  have v₅ : S*P ≤ Q*(R+Y*F p) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hp.2)
    have v₆ := congrArg (· * P) a
    dsimp only at v₆
    linarith only [mul_le_mul_of_nonneg_left bill q,v₆]
  linarith only [v₁,v₂,v₃,v₄,mul_le_mul_of_nonneg_left v₅ hx.1,
    mul_nonneg (mul_nonneg q s) fl]

#print axioms from_rays
end
end Prophet58.Race
