import Residual

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

/-- The finite upper central terms, defined by commutation with arbitrary elements. -/
def UpperTerm (G : GroupLaws A) : Nat → A → Prop
  | 0, z => z = G.one
  | n+1, z => ∀ g, UpperTerm G n (G.comm z g)

/-- A normal perfect subgroup centralizes every finite upper central term.
The generation premise says that subgroup generators may be taken to be
commutators of members, using the subgroup induction principle. -/
theorem perfect_centralizes_upper (N : A → Prop)
    (normalComm : ∀ z x, N x → N (G.comm z x))
    (mulN : ∀ x y, N x → N y → N (x*y))
    (invN : ∀ x, N x → N (G.inv x))
    (perfect : ∀ S : A → Prop, S G.one →
      (∀ x y, S x → S y → S (x*y)) → (∀ x, S x → S (G.inv x)) →
      (∀ x y, N x → N y → S (G.comm x y)) → ∀ x, N x → S x)
    (n : Nat) (z : A) (hz : G.UpperTerm n z) : ∀ x, N x → G.Commutes z x := by
  induction n generalizing z with
  | zero =>
    change z = G.one at hz
    subst z
    exact fun x _ => (G.oneMul x).trans (G.mulOne x).symm
  | succ n ih =>
    let h := G.comm z
    have hc (x y : A) (hx : N x) (hy : N y) : G.Commutes (h x) y :=
      ih (h x) (hz x) y hy
    have hm (x y : A) (hx : N x) (hy : N y) : h (x*y) = h y * h x := by
      have formula : h (x*y) = h y * G.conj (h x) y := by
        unfold h comm conj
        rw [G.inv_mul]
        have cancel (a b : A) : a * G.inv a * b = b := by rw [← G.assoc, G.mulInv, G.oneMul]
        simp only [G.assoc, cancel]
      rw [formula]
      have e : G.conj (h x) y = h x := by
        unfold conj
        rw [hc x y hx hy, ← G.assoc, G.invMul, G.oneMul]
      rw [e]
    have h1 : h G.one = G.one := G.comm_eq_one_iff.mpr ((G.mulOne z).trans (G.oneMul z).symm)
    have hi (x : A) (hx : N x) : h (G.inv x) = G.inv (h x) := by
      have e := hm (G.inv x) x (invN x hx) hx
      rw [G.invMul, h1] at e
      exact (G.inverse_unique e.symm).symm
    apply perfect (G.Commutes z) ((G.mulOne z).trans (G.oneMul z).symm)
      (fun _ _ => G.commutes_mul) (fun _ => G.commutes_inv)
    intro x y hx hy
    apply G.comm_eq_one_iff.mp
    change h (G.inv x * G.inv y * x * y) = G.one
    rw [hm _ _ (invN x hx) (mulN _ _ (invN y hy) (mulN _ _ hx hy)),
        hm _ _ (invN y hy) (mulN _ _ hx hy), hm _ _ hx hy, hi _ hx, hi _ hy]
    have commute := hc x (G.inv (h y)) hx (invN _ (normalComm z y hy))
    unfold Commutes at commute
    rw [G.assoc (h y), commute, ← G.assoc, G.mulInv, G.oneMul, G.mulInv]

end UniversalInvolutionGroup.GroupLaws
