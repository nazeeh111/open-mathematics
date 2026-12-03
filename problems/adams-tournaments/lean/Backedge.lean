import Std

namespace Adam.Backedge

/-- Vertices are their positions in the supplied order. -/
def TriangleFree {n : Nat} (A : Fin n → Fin n → Prop) : Prop :=
  ∀ a b c, a < b → b < c → A c b → A b a → A c a → False

def MaxSpan {n : Nat} (A : Fin n → Fin n → Prop) (i j : Fin n) : Prop :=
  ∀ a b, a < b → A b a → b.val - a.val ≤ j.val - i.val

theorem noShortcut {n : Nat} {A : Fin n → Fin n → Prop}
    (loopless : ∀ x, ¬ A x x) (free : TriangleFree A)
    {i j : Fin n} (ij : i < j) (back : A j i) (maximal : MaxSpan A i j) :
    ∀ x, A j x → A x i → False := by
  intro x jx xi
  have hi : x ≠ i := fun e => loopless i (e ▸ xi)
  have hj : x ≠ j := fun e => loopless j (e ▸ jx)
  by_cases left : x < i
  · have bound := maximal x j (by omega) jx
    omega
  by_cases right : j < x
  · have bound := maximal i x (by omega) xi
    omega
  exact free i x j (by omega) (by omega) jx xi back

theorem sameOutside {V : Type} {A : V → V → Prop}
    (orient : ∀ a b, a ≠ b → (A a b ↔ ¬ A b a))
    {u v : V} (noShort : ∀ x, A u x → A x v → False)
    (noReturn : ∀ x, A v x → A x u → False)
    {x : V} (hu : x ≠ u) (hv : x ≠ v) : A u x ↔ A v x := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    exact noShort x h ((orient x v hv).mpr h')
  · intro h
    apply Classical.byContradiction
    intro h'
    exact noReturn x h ((orient x u hu).mpr h')

#print axioms noShortcut
#print axioms sameOutside
end Adam.Backedge
