import Residual

/-!
Interface for ordered involutory generators. All indices in Lean are
zero based. Bit i represents generator i. The low bits occur on the
left of the product. A row with i > j records [g i,g j].
-/

namespace UniversalInvolutionGroup.PC

structure Data (n : Nat) where
  weight : Fin n → Nat
  tail : Fin n → Fin n → Nat

def word (n : Nat) (x : Nat) : List (Fin n) :=
  (List.finRange n).filter (fun i => x.testBit i.val)

def eval (G : GroupLaws A) (g : Fin n → A) (l : List (Fin n)) : A :=
  l.foldr (fun i z => G.mul (g i) z) G.one

def repr (G : GroupLaws A) (g : Fin n → A) (x : Nat) : A :=
  eval G g (word n x)

structure Coordinates (D : Data n) (A : Type) where
  G : GroupLaws A
  g : Fin n → A
  sq : ∀ i, square G.mul (g i) = G.one
  row : ∀ i j, j < i → G.comm (g i) (g j) = repr G g (D.tail i j)
  encode : A → Fin (2 ^ n)
  decode_encode : ∀ x, repr G g (encode x).val = x
  encode_decode : ∀ x : Fin (2 ^ n), encode (repr G g x.val) = x

def Admissible (D : Data n) : Prop :=
  ∀ {A : Type} (C : Coordinates D A) (x y : A),
    square C.G.mul x = C.G.one → square C.G.mul y = C.G.one →
    fourth C.G.mul (C.G.mul x y) = C.G.one

end UniversalInvolutionGroup.PC
