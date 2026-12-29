import Result
import FinitenessAudit

/-!
Downstream checks of the exported results. The target group can have
any universe level and is never assumed to be finite. The binary
factor at index r is the (r+1)st lower central factor.
-/

namespace UniversalInvolutionGroup.Acceptance

open ColourDescent PC

set_option exponentiation.threshold 300

theorem attained :
    (∀ i : Fin 4, gen i ≠ one ∧ mul (gen i) (gen i) = one) ∧
    (∀ i j : Fin 4, i ≠ j → gen i ≠ gen j) ∧
    (∀ S : Universal 4 → Prop, U.Closed S → (∀ i, S (gen i)) → ∀ x, S x) ∧
    (∀ x y : Universal 4, mul x x = one → mul y y = one →
      fourth mul (mul x y) = one) ∧
    (∃ xs : List (Universal 4), xs.length = 2^268 ∧ xs.Nodup ∧ ∀ x, x ∈ xs) :=
  ⟨four_involution_order.{0}.1.1, four_involution_order.{0}.2.1, four_involution_order.{0}.1.2.1,
    U.pairLaw_iff.mp four_involution_order.{0}.1.2.2, kourovka_20_50.1⟩

theorem every_target {A : Type u} (G : GroupLaws A) (s : Fin 4 → A)
    (marks : ∀ i, s i ≠ G.one ∧ G.mul (s i) (s i) = G.one)
    (generates : ∀ S : A → Prop, G.Closed S → (∀ i, S (s i)) → ∀ x, S x)
    (law : ∀ x y : A, x ≠ G.one → G.mul x x = G.one →
      y ≠ G.one → G.mul y y = G.one → x ≠ y → fourth G.mul (G.mul x y) = G.one) :
    (∃ f : Universal 4 → A, G.MarkedMap s f ∧ (∀ y, ∃ x, f x = y) ∧
      ∀ g : Universal 4 → A, G.MarkedMap s g → g = f) ∧
    (∃ ys : List A, ys.length ≤ 2^268 ∧ ys.Nodup ∧ ∀ y, y ∈ ys) := by
  have h : G.FourInvolutions s :=
    ⟨marks, generates, fun x y hx hy => law x y hx.1 hx.2 hy.1 hy.2⟩
  exact ⟨universal_four G s h, four_involution_order.2.2.2 A G s h⟩

theorem dimensions :
    (∀ x, Lower 10 x → x = one) ∧ (∃ x, Lower 9 x ∧ x ≠ one) ∧
    BinaryFactor 0 4 ∧ BinaryFactor 1 6 ∧ BinaryFactor 2 8 ∧ BinaryFactor 3 18 ∧
    BinaryFactor 4 24 ∧ BinaryFactor 5 44 ∧ BinaryFactor 6 60 ∧ BinaryFactor 7 60 ∧
    BinaryFactor 8 32 ∧ BinaryFactor 9 12 :=
  ⟨kourovka_20_50.2.1.1, kourovka_20_50.2.1.2, kourovka_20_50.2.2.1⟩

theorem pair_law {A : Type} (C : Coordinates table A) (x y : A)
    (hx : C.G.mul x x = C.G.one) (hy : C.G.mul y y = C.G.one) :
    fourth C.G.mul (C.G.mul x y) = C.G.one :=
  table_admissible C x y hx hy

#print axioms attained
#print axioms every_target
#print axioms dimensions
#print axioms pair_law
#print axioms PC.table_admissible
#print axioms kourovka_20_50
#print axioms four_involution_order
#print axioms largest_four

end UniversalInvolutionGroup.Acceptance
