import BinaryExponent

/-!
Lifting a family of simultaneous identities. In a nilpotent group it
is enough to verify them in each image where all their errors are
central. Passing from the bound Z_(n+1) to Z_n uses no hypothesis
that the original involution law descends to quotients.
-/

namespace UniversalInvolutionGroup.GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

def AtHeight (n : Nat) (x y : A) := G.UpperTerm n (G.inv x * y)

theorem height_refl (n : Nat) (x : A) : G.AtHeight n x x := by
  unfold AtHeight
  rw [G.invMul]
  exact G.upper_one n

theorem height_symm {n : Nat} {x y : A} (h : G.AtHeight n x y) : G.AtHeight n y x := by
  have hi := G.upper_inv h
  rw [G.inv_mul, G.inv_inv] at hi
  exact hi

theorem height_trans {n : Nat} {x y z : A} (h : G.AtHeight n x y) (k : G.AtHeight n y z) :
    G.AtHeight n x z := by
  have ht := G.upper_mul h k
  rw [G.assoc, ← G.assoc y, G.mulInv, G.oneMul] at ht
  exact ht

theorem height_mul {n : Nat} {x y u v : A} (hx : G.AtHeight n x u) (hy : G.AtHeight n y v) :
    G.AtHeight n (x*y) (u*v) := by
  have h := G.upper_mul (G.upper_conjugate hx y) hy
  unfold conj at h
  have can (a b : A) : a * G.inv a * b = b := by
    rw [← G.assoc, G.mulInv, G.oneMul]
  simp only [G.assoc, can] at h
  unfold AtHeight
  rw [G.inv_mul, G.assoc]
  exact h

theorem height_inv {n : Nat} {x y : A} (h : G.AtHeight n x y) :
    G.AtHeight n (G.inv x) (G.inv y) := by
  have hi := G.upper_conjugate (G.height_symm h) (G.inv x)
  unfold conj at hi
  rw [G.inv_inv, G.assoc (G.inv y), G.mulInv, G.mulOne] at hi
  unfold AtHeight
  rw [G.inv_inv]
  exact hi

def heightSetoid (n : Nat) : Setoid A :=
  ⟨G.AtHeight n, G.height_refl n, G.height_symm, G.height_trans⟩

def Layer (n : Nat) := Quotient (G.heightSetoid n)
def down (n : Nat) (x : A) : G.Layer n := Quotient.mk _ x

theorem down_kernel (n : Nat) (x : A) : G.down n x = G.down n G.one ↔ G.UpperTerm n x := by
  have test : G.AtHeight n G.one x ↔ G.UpperTerm n x := by
    rw [AtHeight, G.inv_one, G.oneMul]
  exact ⟨fun h => test.mp (Quotient.exact h.symm), fun h => (Quotient.sound (test.mpr h)).symm⟩

def layerLaws (n : Nat) : GroupLaws (G.Layer n) where
  one := G.down n G.one
  mul x y := Quotient.liftOn₂ x y (fun a b => G.down n (a*b))
    (fun _ _ _ _ h k => Quotient.sound (G.height_mul h k))
  inv x := Quotient.liftOn x (fun a => G.down n (G.inv a))
    (fun _ _ h => Quotient.sound (G.height_inv h))
  assoc x y z := Quotient.inductionOn₃ x y z (fun a b c => congrArg (G.down n) (G.assoc a b c))
  oneMul x := Quotient.inductionOn x (fun a => congrArg (G.down n) (G.oneMul a))
  mulOne x := Quotient.inductionOn x (fun a => congrArg (G.down n) (G.mulOne a))
  invMul x := Quotient.inductionOn x (fun a => congrArg (G.down n) (G.invMul a))
  mulInv x := Quotient.inductionOn x (fun a => congrArg (G.down n) (G.mulInv a))

def Central (x : A) := ∀ y, G.Commutes x y

theorem down_central {n : Nat} {x : A} (h : G.UpperTerm (n+1) x) :
    (G.layerLaws n).Central (G.down n x) := by
  intro y
  refine Quotient.inductionOn y ?_
  intro z
  apply (G.layerLaws n).comm_eq_one_iff.mp
  exact (G.down_kernel n _).mpr (h z)

structure Surjection (Q : GroupLaws B) where
  π : A → B
  onto : ∀ y, ∃ x, π x = y
  one : π G.one = Q.one
  mul : ∀ x y, π (x*y) = Q.mul (π x) (π y)
  inv : ∀ x, π (G.inv x) = Q.inv (π x)

def layerMap (n : Nat) : G.Surjection (G.layerLaws n) where
  π := G.down n
  onto z := Quotient.inductionOn z (fun x => ⟨x,rfl⟩)
  one := rfl
  mul _ _ := rfl
  inv _ := rfl

variable {G : GroupLaws A} {Q : GroupLaws B}

theorem Surjection.comm (f : G.Surjection Q) (x y : A) :
    f.π (G.comm x y) = Q.comm (f.π x) (f.π y) := by
  unfold GroupLaws.comm
  simp only [f.mul, f.inv]

theorem Surjection.sq (f : G.Surjection Q) {x : A} (h : square G.mul x = G.one) :
    square Q.mul (f.π x) = Q.one := (f.mul _ _).symm.trans ((congrArg f.π h).trans f.one)

theorem Surjection.square_iter (f : G.Surjection Q) (n : Nat) (x : A) :
    f.π (G.iterateSquare n x) = Q.iterateSquare n (f.π x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterateSquare, iterateSquare, ih, square, square, f.mul]

end UniversalInvolutionGroup.GroupLaws

namespace UniversalInvolutionGroup.ColourDescent

theorem central_lift {I : Type} (errors : I → G4)
    (nilp : ∃ n, ∀ x : G4, U.UpperTerm n x)
    (local_test : ∀ {A : Type} (Q : GroupLaws A) (f : U.Surjection Q),
      (∀ i, Q.Central (f.π (errors i))) → ∀ i, f.π (errors i) = Q.one) :
    ∀ i, errors i = one := by
  obtain ⟨n, h⟩ := nilp
  have lower (m : Nat) (hm : ∀ i, U.UpperTerm m (errors i)) : ∀ i, errors i = one := by
    induction m with
    | zero => exact hm
    | succ m ih =>
      have next := local_test _ (U.layerMap m) (fun i => U.down_central (hm i))
      exact ih (fun i => (U.down_kernel m _).mp (next i))
  exact lower n (fun i => h _)

end UniversalInvolutionGroup.ColourDescent
