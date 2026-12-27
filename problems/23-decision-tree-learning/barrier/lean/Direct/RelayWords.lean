import Direct.RelayProduct
import Direct.RelayThreshold

/-! Covering the exterior of a significant subset. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I]

/-- A common list realizes every assignment on the named positions. -/
def covers (A : Finset (I → Bool)) (D : Finset I) : Prop :=
  ∀ y : I → Bool, ∃ x ∈ A, ∀ i ∈ D, x i = y i

def depends {R : Type} (F : (I → Bool) → R) (D : Finset I) :=
  ∀ x y, (∀ i ∈ D, x i = y i) → F x = F y

variable {S J : Finset I} {w : I → ℕ} {N H V : ℕ}
  {A : Finset (I → Bool)}

/-- Only projection outside a significant subset is needed. -/
theorem exteriors (n : 1 ≤ N) (price : V ≤ H * ∏ i ∈ J, w i)
    (cheap : H^N < V) (sub : J ⊆ S)
    (words : ∀ T ⊆ S, substantial N V (∏ i ∈ T, w i) → covers A (S \ T)) :
    covers A (S \ J) :=
  words J sub (substantial_of_short n cheap price)

variable {D : Finset I} {F : (I → Bool) → ℤ}

omit [DecidableEq I] in
theorem nonzero (a : covers A D) (e : depends F D)
    (nz : ∃ y, F y ≠ 0) : ∃ x ∈ A, F x ≠ 0 := by
  obtain ⟨y,p⟩ := nz
  obtain ⟨x,m,h⟩ := a y
  exact ⟨x,m,by rw [e x y h]; exact p⟩

omit [DecidableEq I] in
theorem variation (a : covers A D) (e : depends F D)
    (change : ∃ y z, F y ≠ F z) : ∃ x ∈ A, ∃ u ∈ A, F x ≠ F u := by
  obtain ⟨y,z,r⟩ := change
  obtain ⟨x,m,h⟩ := a y
  obtain ⟨u,n,k⟩ := a z
  exact ⟨x,m,u,n,by rw [e x y h,e u z k]; exact r⟩

theorem exterior_small {r : ℕ} (few : S.card ≤ r)
    (reserve : ∀ T ⊆ S, T.card ≤ r-2 → ¬ substantial N V (∏ i ∈ T, w i))
    (sub : J ⊆ S) (power : substantial N V (∏ i ∈ J, w i)) :
    (S \ J).card ≤ 1 := by
  have m : ¬ J.card ≤ r-2 := fun h => reserve J sub h power
  have p := card_sdiff_add_card_eq_card sub
  omega

end Direct.Relay
