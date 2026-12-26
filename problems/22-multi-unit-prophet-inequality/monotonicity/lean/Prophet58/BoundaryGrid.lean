/-! Natural number certificates for control trees with a common cutoff.
The action at a vertex need not equal the cutoff. A line can be reused
with more selection opportunities than it initially required. -/
namespace Prophet58.Boundary

def D : Nat := 4000000
def T : Nat := 1000000
def S : Nat := 1000000000000

def test (M q j l r p t u A v B x C : Nat) : Bool :=
  decide (l ≤ j) && decide (r ≤ j+1) && decide (p ≤ q) && decide (x ≤ v) &&
  decide (p*T*x+(D-p)*t*x ≤ p*T*u+(D-p)*t*v) &&
  decide ((p*A+(D-p)*(B+x))*T^M+(D-p)*v*t^M ≤ D*C*T^M+(D-p)*x*t^M)

inductive Good (M q : Nat) : Nat → Nat → Nat → Nat → Prop where
  | zero (b : Nat) : Good M q 0 b 0 0
  | last : Good M q 1 0 S 0
  | step {j b l r u A v B x C : Nat} (p t : Nat)
      (sel : Good M q l (b+1) u A) (rej : Good M q r b v B)
      (h : test M q j l r p t u A v B x C = true) : Good M q (j+1) (b+1) x C

end Prophet58.Boundary
