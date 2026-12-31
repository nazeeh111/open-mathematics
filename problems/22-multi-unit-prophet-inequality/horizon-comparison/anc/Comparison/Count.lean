import Comparison.Funnel
import Comparison.Bill

/-! Scalar bounds on the two quantities that depend on the choice of
capacity inside an interval. All divisions in the executable comparison
have been cleared. -/
namespace Prophet58.Support.Angle
open Channel

def sizeTest (a : Angle) (K h : ℕ) : Bool :=
  let l := a.band.low
  let u := a.band.high
  decide (l < u ∧ (u-l)*K*h ≤
    (u-K)*(K*a.u₀+l*a.v₀) + (K-l)*(K*a.u₁+u*a.v₁))

def priceTest (a : Angle) (K m : ℕ) : Bool :=
  let l := a.band.low
  let u := a.band.high
  decide ((u-K)*a.low.mu+(K-l)*a.high.mu ≤ (u-l)*m)

noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 4600

variable {a : Angle} {K h m : ℕ} {t : ℝ}

theorem interpolant {L H k : ℝ} (eq : k = blend t L H) :
    (H-L)*(1-t)=H-k ∧ (H-L)*t=k-L := by
  unfold blend at eq
  constructor <;> linarith only [eq]

theorem coordinates {k L H u v w z : ℝ} (hp : 0 < k) (eq : k=blend t L H) :
    (H-L)*k*((blend t (u/S) (v/S)+weighted L k H t (w/S) (z/S))*S) =
      (H-k)*(k*u+L*w)+(k-L)*(k*v+H*z) := by
  obtain ⟨l,r⟩ := interpolant eq
  rw [← l,← r]
  have sp := S_pos
  unfold blend weighted
  field_simp
  ring

theorem lower (hl : a.band.low ≤ K) (hu : K ≤ a.band.high)
    (e : Chosen a K t) (hs : sizeTest a K h = true) :
    (h:ℝ)/S ≤ a.stride K t := by
  simp only [sizeTest,decide_eq_true_eq] at hs
  have b := (Nat.cast_le (α:=ℝ)).mpr hs.2
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_sub hu,
     Nat.cast_sub hs.1.le] at b
  have p := sub_pos.mpr ((Nat.cast_lt (α:=ℝ)).mpr hs.1)
  rw [div_le_iff₀ S_pos]
  apply le_of_mul_le_mul_left _ (mul_pos p e.cap)
  unfold stride
  rw [coordinates e.cap e.eq]
  exact b

theorem unitCost {k L H x y R : ℝ} (eq : k=blend t L H) :
    (H-L)*blend t (R*(x/priceUnit)) (R*(y/priceUnit)) =
      R * (((H-k)*x+(k-L)*y)/priceUnit) := by
  obtain ⟨l,r⟩ := interpolant eq
  rw [← l,← r]
  unfold blend
  ring

theorem upper (hl : a.band.low ≤ K) (hu : K ≤ a.band.high)
    (e : Chosen a K t) (s : a.band.low < a.band.high) (hs : priceTest a K m = true) :
    a.amount t ≤ a.band.scaleX * weight m := by
  simp only [priceTest,decide_eq_true_eq] at hs
  have b := (Nat.cast_le (α:=ℝ)).mpr hs
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_sub hu,
     Nat.cast_sub s.le] at b
  have p := sub_pos.mpr ((Nat.cast_lt (α:=ℝ)).mpr s)
  apply le_of_mul_le_mul_left _ p
  unfold amount Tariffs.amount weight
  rw [unitCost e.eq,mul_left_comm ((a.band.high:ℝ)-a.band.low) a.band.scaleX,
     ← mul_div_assoc ((a.band.high:ℝ)-a.band.low) (m:ℝ)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b unit_pos.le)
    (Band.scale_pos e.data.grid).le

end
end Prophet58.Support.Angle


