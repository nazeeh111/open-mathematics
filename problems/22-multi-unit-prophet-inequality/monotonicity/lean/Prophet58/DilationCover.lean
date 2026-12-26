import Prophet58.DilationInput
import Prophet58.DilationSource

/-! An interval is represented by a function returning the least
rejection budget used on that interval. Adjacent functions are joined
by testing the right endpoint of the first interval. -/
namespace Prophet58.Dilation
open Channel

def splice (x : ℕ) (a b : ℕ → ℕ) (k : ℕ) := if k ≤ x then a k else b k

def Covered (l u : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k, l ≤ k → k ≤ u →
    2000 ≤ f k ∧ f k ≤ 56000 ∧
    ∃ (b : Table) (z : Slower), Spline b ∧ z.ok b.meta = true ∧
      z.l ≤ k ∧ k ≤ z.u ∧ f k = z.B

theorem leaf (b : Table) (z : Slower) (o : Spline b) (r : z.ok b.meta = true) :
    Covered z.l z.u (fun _ => z.B) := by
  have h := checks r
  exact fun _ l u => ⟨h.b,h.top,b,z,o,r,l,u,rfl⟩

theorem join {l x u : ℕ} {a b : ℕ → ℕ}
    (k : Covered l x a) (j : Covered (x+1) u b) : Covered l u (splice x a b) := by
  intro n c d
  rw [splice]
  split
  next h => exact k n c h
  next h => exact j n (Nat.lt_of_not_ge h) d

end Prophet58.Dilation
