import Direct.OrderedQueries
import Direct.OrderedProduct
import Direct.OrderedMiddle

open Finset Direct.Ordered
open scoped Classical
noncomputable section
namespace CheckOrdered

variable {I J : Type} [Fintype I] [Fintype J]
variable {f : Finset I → Prop}

theorem discover (inc : Monotone f) (P A : Finset I) :
    (∃ x, Test f P A x ∧ f x) ↔ ∃ b, First f b ∧ b ∩ P = A :=
  exact_prefix inc P A

theorem failures (inc : Monotone f) (P A : Finset I) :
    (univ.filter fun x => Test f P A x ∧ ¬ f x).card ≤ (highs f).card :=
  negative_count inc P A

theorem total {t : Tree I} {n q : ℕ} {P : ℕ → Finset I}
    {U : Finset (ℕ × Finset I)} {Z : Finset (Finset I)}
    (ok : ∀ x, t.read x ↔ f x) (h : Run f n P U Z q) :
    q ≤ (n+1)*t.size ∧ (lows f).card + (highs f).card ≤ t.size :=
  ⟨queries ok h,Tree.boundary ok⟩

theorem groups {A : Boxes I J} {t : Tree (I × J)} {R : ℕ}
    (ok : t.separates A) (pos : 1 ≤ R) (cost : ∀ i, (A i).price ≤ R) :
    (∏ i, (A i).price) ≤ R * max 1 t.cherries :=
  Direct.Ordered.product ok pos cost

variable {M : Type} [Monoid M] [Fintype M]
variable {C : M → Prop} {u z p q t : M}

theorem exchange (inside : Inside C) (hu : C u) (same : Same C u z)
    (left : p*u*t=p) (right : t*u*q=q) :
    p*z*q=p*u*q :=
  Direct.Ordered.swap inside hu same left right

omit [Fintype M] in
theorem profile (inside : Inside C) (hu : C u) (g : M) :
    regularAt g u ↔ ∃ v, C v ∧ v*u*v=v ∧ regularAt g v :=
  stable_profile inside hu

theorem repeated (inside : Inside C) (hu : C u) (same : Same C u z)
    {l r a b e f : M} (pre : p=l*a) (post : q=b*r)
    (preloop : l*e=l) (postloop : f*r=r)
    (left : regularAt e (p*u*q)) (right : regularAt f (p*u*q)) :
    p*z*q=p*u*q :=
  Direct.Ordered.between inside hu same pre post preloop postloop left right

theorem interior (inside : Inside C) (hu : C u) (same : Same C u z)
    (low : Below p (p*u*q)) (high : Below q (p*u*q))
    (reg : ∃ v, p*u*q*v*(p*u*q)=p*u*q) :
    p*z*q=p*u*q :=
  Direct.Ordered.middle inside hu same low high reg

end CheckOrdered
#print axioms CheckOrdered.discover
#print axioms CheckOrdered.failures
#print axioms CheckOrdered.total
#print axioms CheckOrdered.groups
#print axioms CheckOrdered.exchange
#print axioms CheckOrdered.interior
#print axioms CheckOrdered.profile
#print axioms CheckOrdered.repeated
