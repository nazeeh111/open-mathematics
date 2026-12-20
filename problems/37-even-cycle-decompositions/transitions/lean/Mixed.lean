import Std

/- The selected generator in each group is w or v(z). Restricting to
   the chosen sites sends it to zero or to z, respectively. -/
namespace Transitions
variable {E : Type}

structure Lin (add : E → E → E) (zero : E) (f : E → Bool) : Prop where
  empty : f zero = false
  sum : ∀ a b, f (add a b) = (f a ^^ f b)

inductive Span (add : E → E → E) (zero : E) (A : E → Prop) : E → Prop where
  | empty : Span add zero A zero
  | term {x} : A x → Span add zero A x
  | sum {x y} : Span add zero A x → Span add zero A y → Span add zero A (add x y)

structure Selection (E : Type) where
  add : E → E → E
  zero : E
  W : E → Prop
  R : E → Prop
  chosen : E → Prop
  P : E → E
  B : E → E → Bool
  q : E
  h : E → Bool
  L : E → Bool
  M : E → Bool
  zeroP : P zero = zero
  sumP : ∀ a b, P (add a b) = add (P a) (P b)
  adjoint : ∀ a b, B (P a) b = B a (P b)
  linB : ∀ a, Lin add zero (B a)
  linh : Lin add zero h
  linL : Lin add zero L
  linM : Lin add zero M
  annihilateL : ∀ a, (∀ w, W w → B a w = false) → L a = false
  annihilateM : ∀ a, R a → W a → M a = false
  -- Spanning the two coefficient spaces, by separation of functionals.
  separates : ∀ y θ, W y → Lin add zero θ →
    (∀ u, R u → W u → θ u = false) →
    (∀ v, chosen v → (B y (P v) ^^ θ v) = false) →
    R y ∧ ∀ u, R u → θ u = false
  -- Local generation from surjectivity or injectivity on each group.
  generate : ∀ y, R y → (∀ u, R u → B (P y) u = false) → Span add zero chosen y
  fits : ∀ v, chosen v → (L (P v) ^^ M v) = (h v ^^ B q (P v))

namespace Selection
variable (d : Selection E)

theorem combine (x : E) (sx : Span d.add d.zero d.chosen x) :
    (d.L (d.P x) ^^ d.M x) = (d.h x ^^ d.B d.q (d.P x)) := by
  have shuffle : ∀ a b c e : Bool, (a ^^ b ^^ (c ^^ e)) = (a ^^ c ^^ (b ^^ e)) := by decide
  induction sx with
  | empty =>
    rw [d.zeroP,d.linL.empty,d.linM.empty,d.linh.empty,(d.linB d.q).empty]
  | term h => exact d.fits _ h
  | sum _ _ x y =>
    rw [d.sumP,d.linL.sum,d.linM.sum,d.linh.sum,(d.linB d.q).sum,shuffle,x,y]
    exact shuffle _ _ _ _

theorem enter (y : E) (hy : d.W y) (rad : ∀ w, d.W w → d.B (d.P y) w = false) :
    d.R y ∧ ∀ u, d.R u → d.B (d.P y) u = false := by
  apply d.separates y (d.B (d.P y)) hy (d.linB _) (fun u _ => rad u)
  intro v _
  rw [d.adjoint,Bool.xor_self]

theorem criterion (y : E) (hy : d.W y) (rad : ∀ w, d.W w → d.B (d.P y) w = false) :
    d.h y = d.B d.q (d.P y) := by
  obtain ⟨r,ort⟩ := d.enter y hy rad
  have eq := d.combine y (d.generate y r ort)
  rw [d.annihilateL _ rad,d.annihilateM _ r hy] at eq
  exact (show ∀ i j : Bool, (false ^^ false) = (i ^^ j) → i = j by decide) _ _ eq

end Selection

theorem twoLabels (a b : Bool × Bool) :
    ((a.1 && b.2) ^^ (a.2 && b.1)) = true → a ≠ b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  revert i j k l
  decide

theorem pairedParity (u v w : Bool)
    (disjoint : w = (u ^^ v)) (l : w = u) (r : w = v) :
    u = false ∧ v = false := by
  revert u v w
  decide

theorem onlyOne {T D : Type} (U : T → Prop) (pair : D → T → Bool)
    (list : T → Prop) (Q : T → Bool)
    (separates : ∀ a b, (∀ z, list z → pair a z = pair b z) → a = b)
    (failure : D → Prop)
    (forces : ∀ a, failure a → ∀ z, U z → list z → (Q z ^^ pair a z) = true)
    (uses : ∀ z, list z → U z) :
    ∀ a b, failure a → failure b → a = b := by
  intro a b fa fb
  apply separates
  intro z hz
  exact (show ∀ x y u : Bool, (u ^^ x) = true → (u ^^ y) = true → x = y by decide)
    _ _ _ (forces a fa z (uses z hz) hz) (forces b fb z (uses z hz) hz)

end Transitions
