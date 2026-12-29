import SupportCompact
import SupportInfimum
import SupportObstruction

/-! Independent applications at the intended real-coordinate and
binary witness types. The last example checks the known gap. -/

namespace PalletLoading.Support.AdvancedAudit
open AxisChange Lines

def placement (W H a b n : ℕ) : Prop :=
  ∃ w h : Fin n → ℤ, (∀ i, (w i = a ∧ h i = b) ∨ (w i = b ∧ h i = a)) ∧
  ∃ x y : Fin n → ℝ,
    (∀ i, (0:ℝ)≤x i ∧ (0:ℝ)≤y i ∧ x i+w i≤(W:ℝ) ∧ y i+h i≤(H:ℝ)) ∧
    (∀ i j, i≠j → x i+w i≤x j ∨ x j+w j≤x i ∨ y i+h i≤y j ∨ y j+h j≤y i)

theorem original_model (W H a b n : ℕ) : placement W H a b n ↔ RealPacks W H a b n := by
  simp only [placement,RealPacks,Fits,Int.cast_zero,Int.cast_natCast]

theorem thresholds (n : ℕ) :
    (placement 164 135 7 23 n ↔ n≤136) ∧
    (placement 39 15 4 5 n ↔ n≤27) :=
  ⟨(original_model _ _ _ _ n).trans (Cover.exact_count n),
   (original_model _ _ _ _ n).trans (ThirtyNine.exact_count n)⟩

example (X Y u v m : ℕ) (s : m∣u ∨ m∣v)
    (x : ∀ i j, i*7+j*23≤164 → i*u+j*v≤X)
    (y : ∀ i j, i*7+j*23≤135 → i*u+j*v≤Y) :
    137*(u*v)+min (X%m*(Y%m)) ((m-X%m)*(m-Y%m)) ≤ X*Y :=
  Cover.all_common s x y

example (X Y u v m : ℕ) (hm : 0<m) (s : m∣u ∨ m∣v)
    (x : ∀ i j, i*4+j*5≤39 ↔ i*u+j*v≤X)
    (y : ∀ i j, i*4+j*5≤15 ↔ i*u+j*v≤Y) :
    86*(u*v)+8*u+3*min (X%m*(Y%m)) ((m-X%m)*(m-Y%m)) ≤ 3*(X*Y) :=
  ThirtyNine.margin hm s ⟨x,y⟩

example : IsGLB ThirtyNine.bounds ((86:ℝ)/3) ∧ (86:ℝ)/3 ∉ ThirtyNine.bounds :=
  ThirtyNine.infimum

def short (W H : ℕ) (p : Probe) : Prop :=
  let d := 7+8*((W+H+1).log2+1)
  p.u<2^d ∧ p.v<2^d ∧ p.r<2^d ∧ p.s<2^d ∧ p.m<2^d

def positive (p : Probe) : Prop := 0<p.u ∧ 0<p.v ∧ 0<p.r ∧ 0<p.s ∧ 0<p.m
def unit (p : Probe) : Prop := (p.u=p.m ∧ p.r=p.m) ∨ (p.v=p.m ∧ p.s=p.m)

def passes (W H a b k l : ℕ) : Prop :=
  ∀ X Y u v r s m : ℕ, 0<m →
    (∀ i j : ℕ, i*a+j*b≤W → i*u+j*v≤X) → (∀ i j : ℕ, i*a+j*b≤H → i*r+j*s≤Y) →
    (m∣v ∨ m∣r) → (m∣u ∨ m∣s) →
    k*(v*r)+l*(u*s)+min (X%m*(Y%m)) ((m-X%m)*(m-Y%m)) ≤ X*Y

theorem witnesses (W H a b n : ℕ) (ha : 0<a) (hb : 0<b) :
    (∃ p q, positive p ∧ positive q ∧ unit p ∧ unit q ∧ short W H p ∧ short W H q ∧
      verify W H a b n p q=true) ↔ ¬∃ k l, k+l=n ∧ passes W H a b k l :=
  compact_bits_iff ha hb

theorem sound (W H a b n : ℕ) (p q : Probe) (ok : verify W H a b n p q=true) :
    ¬placement W H a b n := fun h => verify_sound ok ((original_model _ _ _ _ _).mp h)

example : verify 164 135 7 23 136 Cover.lower Cover.upper = false ∧
    verify 164 135 7 23 137 Cover.lower Cover.upper = true ∧
    verify 39 15 4 5 27 ⟨1,1,1,1,1⟩ ⟨1,1,1,1,1⟩ = false ∧
    verify 39 15 4 5 28 ⟨1,1,1,1,1⟩ ⟨1,1,1,1,1⟩ = true := by decide

theorem gap : ¬placement 24 22 3 5 35 ∧ ¬∃ p q, verify 24 22 3 5 35 p q=true :=
  ⟨fun h => Gap.no_35 ((original_model _ _ _ _ _).mp h),Gap.no_certificate⟩

#print axioms original_model
#print axioms thresholds
#print axioms witnesses
#print axioms sound
#print axioms gap
end PalletLoading.Support.AdvancedAudit
