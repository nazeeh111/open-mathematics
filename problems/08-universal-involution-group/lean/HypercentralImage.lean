import ColourDescent
import PerfectCentralizer

/-!
Construction of the quotient by the union of the finite upper central
terms. Every computation downstairs is made with group laws only.
-/

namespace UniversalInvolutionGroup

namespace GroupLaws

variable (G : GroupLaws A)
local infixr:70 " * " => G.mul

theorem comm_one_left (z : A) : G.comm G.one z = G.one :=
  G.comm_eq_one_iff.mpr ((G.oneMul _).trans (G.mulOne _).symm)

theorem comm_one_right (z : A) : G.comm z G.one = G.one :=
  G.comm_eq_one_iff.mpr ((G.mulOne _).trans (G.oneMul _).symm)

theorem comm_mul_left (x y z : A) :
    G.comm (x*y) z = G.conj (G.comm x z) y * G.comm y z := by
  unfold comm conj
  rw [G.inv_mul]
  have can (a b : A) : a * G.inv a * b = b := by
    rw [← G.assoc, G.mulInv, G.oneMul]
  simp only [G.assoc, can]

theorem comm_mul_right (x y z : A) :
    G.comm x (y*z) = G.comm x z * G.conj (G.comm x y) z := by
  unfold comm conj
  rw [G.inv_mul]
  have can (a b : A) : a * G.inv a * b = b := by
    rw [← G.assoc, G.mulInv, G.oneMul]
  simp only [G.assoc, can]

theorem comm_inv_left (x z : A) :
    G.comm (G.inv x) z = G.inv (G.conj (G.comm x z) (G.inv x)) := by
  have h := G.comm_mul_left x (G.inv x) z
  rw [G.mulInv, G.comm_one_left] at h
  exact (G.inverse_unique h.symm).symm

theorem inv_one : G.inv G.one = G.one := G.inverse_unique (G.oneMul _)

theorem upper_one (n : Nat) : G.UpperTerm n G.one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    intro g
    rwa [G.comm_one_left]

theorem upper_step {x : A} {n : Nat} (h : G.UpperTerm n x) : G.UpperTerm (n+1) x := by
  induction n generalizing x with
  | zero =>
    change x = G.one at h
    rw [h]
    exact G.upper_one 1
  | succ n ih => exact fun g => ih (h g)

theorem upper_mono {x : A} {n m : Nat} (h : G.UpperTerm n x) (e : n ≤ m) :
    G.UpperTerm m x := by
  induction e with
  | refl => exact h
  | step _ ih => exact G.upper_step ih

theorem upper_conjugate {x : A} {n : Nat} (h : G.UpperTerm n x) (g : A) :
    G.UpperTerm n (G.conj x g) := by
  induction n generalizing x with
  | zero =>
    change x = G.one at h
    rw [h, G.conj_one]
    rfl
  | succ n ih =>
    intro z
    have hz := ih (h (G.conj z (G.inv g)))
    rw [G.conjugate_comm, G.conj_comp, G.invMul,
      G.conjugate_fixed ((G.mulOne z).trans (G.oneMul z).symm)] at hz
    exact hz

theorem upper_mul {n : Nat} {x y : A} (hx : G.UpperTerm n x) (hy : G.UpperTerm n y) :
    G.UpperTerm n (x*y) := by
  induction n generalizing x y with
  | zero =>
    change x = G.one at hx
    change y = G.one at hy
    rw [hx, hy, G.oneMul]
    rfl
  | succ n ih =>
    intro z
    rw [G.comm_mul_left]
    exact ih (G.upper_conjugate (hx z) y) (hy z)

theorem upper_inv {n : Nat} {x : A} (hx : G.UpperTerm n x) :
    G.UpperTerm n (G.inv x) := by
  induction n generalizing x with
  | zero =>
    change x = G.one at hx
    rw [hx, G.inv_one]
    rfl
  | succ n ih =>
    intro z
    rw [G.comm_inv_left]
    exact ih (G.upper_conjugate (hx z) (G.inv x))

def Hyper (x : A) : Prop := ∃ n, G.UpperTerm n x

theorem hyper_one : G.Hyper G.one := ⟨0, rfl⟩

theorem hyper_inv {x : A} (h : G.Hyper x) : G.Hyper (G.inv x) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, G.upper_inv hn⟩

theorem hyper_mul {x y : A} (hx : G.Hyper x) (hy : G.Hyper y) : G.Hyper (x*y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨n+m, G.upper_mul (G.upper_mono hn (by omega)) (G.upper_mono hm (by omega))⟩

theorem hyper_conjugate {x : A} (hx : G.Hyper x) (g : A) : G.Hyper (G.conj x g) := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, G.upper_conjugate hn g⟩

theorem hyper_comm {x : A} (hx : G.Hyper x) (g : A) : G.Hyper (G.comm x g) :=
  G.hyper_mul (G.hyper_inv hx) (G.hyper_conjugate hx g)

theorem upper_surjection (f : A → A) (onto : ∀ x, ∃ y, f y = x) (ho : f G.one = G.one)
    (hm : ∀ x y, f (x*y) = f x * f y) (hi : ∀ x, f (G.inv x) = G.inv (f x))
    {n : Nat} {x : A} (hx : G.UpperTerm n x) : G.UpperTerm n (f x) := by
  induction n generalizing x with
  | zero =>
    change x = G.one at hx
    rw [hx, ho]
    rfl
  | succ n ih =>
    intro z
    obtain ⟨y, rfl⟩ := onto z
    have h := ih (hx y)
    simp only [comm, hm, hi] at h
    exact h

def hyperRelation (x y : A) : Prop := G.Hyper (G.inv x * y)

theorem rel_refl (x : A) : G.hyperRelation x x := by
  unfold hyperRelation
  rw [G.invMul]
  exact G.hyper_one

theorem rel_symm {x y : A} (h : G.hyperRelation x y) : G.hyperRelation y x := by
  have hi := G.hyper_inv h
  rw [G.inv_mul, G.inv_inv] at hi
  exact hi

theorem rel_trans {x y z : A} (h : G.hyperRelation x y) (k : G.hyperRelation y z) :
    G.hyperRelation x z := by
  have ht := G.hyper_mul h k
  rw [G.assoc, ← G.assoc y, G.mulInv, G.oneMul] at ht
  exact ht

theorem rel_mul {x y u v : A} (hx : G.hyperRelation x u) (hy : G.hyperRelation y v) :
    G.hyperRelation (x*y) (u*v) := by
  have h := G.hyper_mul (G.hyper_conjugate hx y) hy
  unfold conj at h
  have can (a b : A) : a * G.inv a * b = b := by
    rw [← G.assoc, G.mulInv, G.oneMul]
  simp only [G.assoc, can] at h
  unfold hyperRelation
  rw [G.inv_mul, G.assoc]
  exact h

theorem rel_inv {x y : A} (h : G.hyperRelation x y) : G.hyperRelation (G.inv x) (G.inv y) := by
  have hi := G.hyper_conjugate (G.rel_symm h) (G.inv x)
  unfold conj at hi
  rw [G.inv_inv, G.assoc (G.inv y), G.mulInv, G.mulOne] at hi
  unfold hyperRelation
  rw [G.inv_inv]
  exact hi

def hyperSetoid : Setoid A :=
  ⟨G.hyperRelation, G.rel_refl, G.rel_symm, G.rel_trans⟩

def CentralQuot := Quotient G.hyperSetoid

def project (x : A) : G.CentralQuot := Quotient.mk _ x

theorem kernel (x : A) : G.project x = G.project G.one ↔ G.Hyper x := by
  have test : G.hyperRelation G.one x ↔ G.Hyper x := by
    rw [hyperRelation, G.inv_one, G.oneMul]
  exact ⟨fun h => test.mp (Quotient.exact h.symm), fun h => (Quotient.sound (test.mpr h)).symm⟩

def quotientLaws : GroupLaws G.CentralQuot where
  one := G.project G.one
  mul x y := Quotient.liftOn₂ x y (fun a b => G.project (a*b))
    (fun _ _ _ _ h k => Quotient.sound (G.rel_mul h k))
  inv x := Quotient.liftOn x (fun a => G.project (G.inv a))
    (fun _ _ h => Quotient.sound (G.rel_inv h))
  assoc x y z := Quotient.inductionOn₃ x y z (fun a b c => congrArg G.project (G.assoc a b c))
  oneMul x := Quotient.inductionOn x (fun a => congrArg G.project (G.oneMul a))
  mulOne x := Quotient.inductionOn x (fun a => congrArg G.project (G.mulOne a))
  invMul x := Quotient.inductionOn x (fun a => congrArg G.project (G.invMul a))
  mulInv x := Quotient.inductionOn x (fun a => congrArg G.project (G.mulInv a))

end GroupLaws

namespace ColourDescent

theorem common_height (t : Mark → G4) (h : ∀ i, U.Hyper (t i)) :
    ∃ n, ∀ i, U.UpperTerm n (t i) := by
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  obtain ⟨c, hc⟩ := h 2
  obtain ⟨d, hd⟩ := h 3
  refine ⟨a+b+c+d, ?_⟩
  intro i
  match i with
  | 0 => exact U.upper_mono ha (by omega)
  | 1 => exact U.upper_mono hb (by omega)
  | 2 => exact U.upper_mono hc (by omega)
  | 3 => exact U.upper_mono hd (by omega)

theorem upper_marked {x : G4} {n : Nat} (h : ∀ i, U.UpperTerm n (U.comm x (gen i))) :
    U.UpperTerm (n+1) x := by
  intro y
  refine induction_on_marks (fun g => U.UpperTerm n (U.comm x g)) ?_ ?_ y
  · change U.UpperTerm n (U.comm x U.one)
    rw [U.comm_one_right]
    exact U.upper_one n
  · intro g i hg
    change U.UpperTerm n (U.comm x (U.mul g (gen i)))
    rw [U.comm_mul_right]
    exact U.upper_mul (h i) (U.upper_conjugate hg _)

theorem hyper_marked {x : G4} (h : ∀ i, U.Hyper (U.comm x (gen i))) :
    U.Hyper x := by
  obtain ⟨n, hn⟩ := common_height _ h
  exact ⟨n+1, upper_marked hn⟩

def reduction : Image U.CentralQuot where
  G := U.quotientLaws
  π := U.project
  onto := fun z => Quotient.inductionOn z (fun x => ⟨x, rfl⟩)
  mapOne := rfl
  mapMul := fun _ _ => rfl
  mapInv := fun _ => rfl
  detect := by
    intro z
    refine Quotient.inductionOn z ?_
    intro x h
    apply (U.kernel x).mpr
    apply hyper_marked
    intro i
    apply (U.kernel _).mp
    exact U.quotientLaws.comm_eq_one_iff.mpr (h i)

theorem nilpotent_of_collapse (h : ∀ z, z = reduction.G.one) :
    ∃ n, ∀ x : G4, U.UpperTerm n x := by
  obtain ⟨n, hn⟩ := common_height gen (fun i => (U.kernel (gen i)).mp (h _))
  refine ⟨n, ?_⟩
  intro x
  exact induction_on_marks (U.UpperTerm n) (U.upper_one n)
    (fun _ i h' => U.upper_mul h' (hn i)) x

end ColourDescent
end UniversalInvolutionGroup
