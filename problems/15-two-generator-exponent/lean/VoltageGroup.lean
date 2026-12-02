import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-! Generic finite voltage group and permutation-kernel lemmas.

These are kernel-checked algebraic theorems. They do not import the numerical
certificate or assert that its loop checks instantiate the hypotheses.
The form has values in ZMod 8, so its coefficient-four embedding is explicit
in `fromBinary`. No symmetry of the bilinear form is assumed.
-/
namespace VoltageGroup
noncomputable section
universe u v w

abbrev Vector (J : Type u) := J → ZMod 2
abbrev Form (J : Type u) := Vector J →+ (Vector J →+ ZMod 8)

def fourBit : ZMod 2 →+ ZMod 8 where
  toFun b := 4 * (b.val : ZMod 8)
  map_zero' := by decide
  map_add' := by decide

def fromBinary {J : Type u} (b : Vector J →+ (Vector J →+ ZMod 2)) : Form J where
  toFun a := fourBit.comp (b a)
  map_zero' := by ext a; simp
  map_add' a c := by ext d; simp

@[simp] theorem fromBinary_apply {J : Type u}
    (b : Vector J →+ (Vector J →+ ZMod 2)) (a c : Vector J) :
    fromBinary b a c = 4 * ((b a c).val : ZMod 8) := rfl

private theorem vector_double {J : Type u} (a : Vector J) : a+a=0 := by
  funext j
  change a j+a j=0
  rw [← two_mul, show (2 : ZMod 2)=0 by decide, zero_mul]

theorem form_double {J : Type u} (b : Form J) (a c : Vector J) :
    b a c + b a c = 0 := by
  have h := congrArg (fun f : Vector J →+ ZMod 8 => f c) (b.map_add a a)
  rw [vector_double, map_zero] at h
  simpa using h.symm

@[ext] structure Carrier (J : Type u) where
  linear : Vector J
  scalar : ZMod 8

private def product {J : Type u} (b : Form J) (x y : Carrier J) : Carrier J :=
  ⟨x.linear+y.linear, x.scalar+y.scalar+b x.linear y.linear⟩
private def inverse {J : Type u} (b : Form J) (x : Carrier J) : Carrier J :=
  ⟨-x.linear, -x.scalar+b x.linear x.linear⟩

-- The form is a parameter of the group structure, carried by a type synonym.
def GroupOf {J : Type u} (_b : Form J) := Carrier J

instance {J : Type u} (b : Form J) : Group (GroupOf b) where
  one := ⟨0,0⟩
  mul := product b
  inv := inverse b
  mul_assoc x y z := by
    apply Carrier.ext
    · exact add_assoc _ _ _
    · change (x.scalar+y.scalar+b x.linear y.linear)+z.scalar+
          b (x.linear+y.linear) z.linear =
        x.scalar+(y.scalar+z.scalar+b y.linear z.linear)+
          b x.linear (y.linear+z.linear)
      simp only [map_add, AddMonoidHom.add_apply]
      ring
  one_mul x := by
    apply Carrier.ext
    · exact zero_add _
    · change 0+x.scalar+b 0 x.linear=x.scalar
      simp
  mul_one x := by
    apply Carrier.ext
    · exact add_zero _
    · change x.scalar+0+b x.linear 0=x.scalar
      simp
  inv_mul_cancel x := by
    apply Carrier.ext
    · exact neg_add_cancel _
    · change (-x.scalar+b x.linear x.linear)+x.scalar+b (-x.linear) x.linear=0
      simp only [map_neg, AddMonoidHom.neg_apply]
      ring

@[simp] theorem mul_linear {J : Type u} (b : Form J) (x y : GroupOf b) :
    ((x*y : GroupOf b) : Carrier J).linear=x.linear+y.linear := rfl
@[simp] theorem mul_scalar {J : Type u} (b : Form J) (x y : GroupOf b) :
    ((x*y : GroupOf b) : Carrier J).scalar=x.scalar+y.scalar+b x.linear y.linear := rfl
@[simp] theorem one_linear {J : Type u} (b : Form J) :
    ((1 : GroupOf b) : Carrier J).linear=0 := rfl
@[simp] theorem one_scalar {J : Type u} (b : Form J) :
    ((1 : GroupOf b) : Carrier J).scalar=0 := rfl

theorem square {J : Type u} (b : Form J) (x : GroupOf b) :
    x^2 = (⟨0,2*x.scalar+b x.linear x.linear⟩ : GroupOf b) := by
  rw [pow_two]
  apply Carrier.ext
  · exact vector_double _
  · exact congrArg (fun z => z+b x.linear x.linear) (two_mul x.scalar).symm

theorem square_central {J : Type u} (b : Form J) (x y : GroupOf b) :
    Commute (x^2) y := by
  change x^2*y=y*x^2
  rw [square]
  apply Carrier.ext
  · simp
  · simp [add_comm]

theorem pow_eight {J : Type u} (b : Form J) (x : GroupOf b) : x^8=1 := by
  rw [show (8 : ℕ)=2*2*2 by decide, pow_mul, pow_mul]
  simp only [square b, map_zero, AddMonoidHom.zero_apply, add_zero]
  apply Carrier.ext
  · rfl
  · change 2*(2*(2*x.scalar+b x.linear x.linear))=0
    have hb := form_double b x.linear x.linear
    have h8 : (8 : ZMod 8)=0 := by decide
    calc
      2*(2*(2*x.scalar+b x.linear x.linear)) =
          8*x.scalar+2*(b x.linear x.linear+b x.linear x.linear) := by ring
      _ = 0 := by rw [h8,hb]; simp

instance {J : Type u} [Finite J] (b : Form J) : Finite (GroupOf b) :=
  Finite.of_injective (fun x : GroupOf b => (x.linear,x.scalar)) (by
    intro x y h
    exact Carrier.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem exponent_dvd_eight {J : Type u} (b : Form J) :
    Monoid.exponent (GroupOf b) ∣ 8 :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (pow_eight b)

-- Doubling kills every path-ordering correction. Thus the square depends
-- only on the sum of scalar labels and on the binary edge-count vector.
theorem double_scalar_product {J : Type u} (b : Form J) (xs : List (GroupOf b)) :
    2*(xs.prod : GroupOf b).scalar = 2*(xs.map Carrier.scalar).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, mul_scalar, List.map_cons, List.sum_cons]
    have hb := form_double b x.linear (xs.prod : GroupOf b).linear
    have hb' : 2*b x.linear (xs.prod : GroupOf b).linear=0 := by rw [two_mul]; exact hb
    rw [mul_add,mul_add,hb',add_zero,ih,mul_add]

theorem linear_product {J : Type u} (b : Form J) (xs : List (GroupOf b)) :
    (xs.prod : GroupOf b).linear=(xs.map Carrier.linear).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.prod_cons,mul_linear,List.map_cons,List.sum_cons,ih]

theorem square_of_path {J : Type u} (b : Form J) (xs : List (GroupOf b)) :
    xs.prod^2 = (⟨0, 2*(xs.map Carrier.scalar).sum +
      b (xs.map Carrier.linear).sum (xs.map Carrier.linear).sum⟩ : GroupOf b) := by
  rw [square,double_scalar_product,linear_product]

theorem square_of_binary_path {J : Type u}
    (b : Vector J →+ (Vector J →+ ZMod 2))
    (xs : List (GroupOf (fromBinary b))) :
    xs.prod^2 = (⟨0, 2*(xs.map Carrier.scalar).sum +
      4*((b (xs.map Carrier.linear).sum (xs.map Carrier.linear).sum).val : ZMod 8)⟩ :
        GroupOf (fromBinary b)) := by
  exact square_of_path (fromBinary b) xs

theorem path_square_identity_iff {J : Type u} (b : Form J) (xs : List (GroupOf b)) :
    xs.prod^2=1 ↔ 2*(xs.map Carrier.scalar).sum +
      b (xs.map Carrier.linear).sum (xs.map Carrier.linear).sum=0 := by
  rw [square_of_path b xs]
  constructor
  · intro h
    exact congrArg Carrier.scalar h
  · intro h
    apply Carrier.ext
    · rfl
    · exact h

/-- The cancellation of a stem and its reverse can also be handled entirely
inside the voltage group: all squares are central. -/
theorem square_conjugate {J : Type u} (b : Form J) (p x : GroupOf b) :
    (p*x*p⁻¹)^2=x^2 := by
  calc
    (p*x*p⁻¹)^2 = p*x^2*p⁻¹ := by simp [pow_two,mul_assoc]
    _ = x^2 := by rw [(square_central b x p).eq.symm]; simp [mul_assoc]

theorem reverse_label_scalar {J : Type u} (b : Form J) (x : GroupOf b)
    (h : b x.linear x.linear=0) : (x⁻¹ : GroupOf b).scalar = -x.scalar := by
  change -x.scalar+b x.linear x.linear = -x.scalar
  rw [h,add_zero]

section Permutations
variable {Q : Type v} {K : Type w} [Group K]

/-- A base permutation with arbitrary right voltage on each base point. -/
def voltageStep (σ : Equiv.Perm Q) (t : Q → K) : Equiv.Perm (Q × K) where
  toFun x := (σ x.1, x.2*t x.1)
  invFun x := (σ.symm x.1, x.2*(t (σ.symm x.1))⁻¹)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem voltageStep_apply (σ : Equiv.Perm Q) (t : Q → K) (q : Q) (k : K) :
    voltageStep σ t (q,k)=(σ q,k*t q) := rfl

theorem voltageStep_mul (σ τ : Equiv.Perm Q) (s t : Q → K) :
    voltageStep σ s * voltageStep τ t =
      voltageStep (σ*τ) (fun q => t q*s (τ q)) := by
  apply Equiv.ext
  intro x
  rcases x with ⟨q,k⟩
  simp [Equiv.Perm.mul_apply,mul_assoc]

/-- Exactly the fiber equivariance used in the kernel argument; it is stable
under composition and inverse, hence under taking generated subgroups. -/
def fiberEquivariant : Subgroup (Equiv.Perm (Q × K)) where
  carrier := {p | ∀ q h k, p (q,h*k)=((p (q,k)).1,h*(p (q,k)).2)}
  one_mem' := by intro q h k; rfl
  mul_mem' {p r} hp hr := by
    intro q h k
    change p (r (q,h*k)) = ((p (r (q,k))).1,h*(p (r (q,k))).2)
    rw [hr,hp]
  inv_mem' {p} hp := by
    intro q h k
    apply p.injective
    change p (p.symm (q,h*k)) = p ((p.symm (q,k)).1,h*(p.symm (q,k)).2)
    rw [hp]
    simp only [Prod.mk.eta,Equiv.apply_symm_apply]

theorem voltageStep_equivariant (σ : Equiv.Perm Q) (t : Q → K) :
    voltageStep σ t ∈ fiberEquivariant := by
  intro q h k
  simp only [voltageStep_apply,mul_assoc]

/-- A permutation fixing the base and commuting with left fiber translations
is itself a right translation on each fiber. -/
theorem kernel_is_fiber_translation (p : Equiv.Perm (Q × K))
    (base : ∀ q k, (p (q,k)).1=q)
    (equivariant : ∀ q h k,
      p (q,h*k)=((p (q,k)).1,h*(p (q,k)).2)) :
    ∀ q k, p (q,k)=(q,k*(p (q,1)).2) := by
  intro q k
  simpa only [mul_one,base] using equivariant q k 1

theorem fiber_translation_power (p : Equiv.Perm (Q × K)) (t : Q → K)
    (h : ∀ q k, p (q,k)=(q,k*t q)) (n : ℕ) :
    ∀ q k, (p^n) (q,k)=(q,k*(t q)^n) := by
  induction n with
  | zero => intro q k; simp
  | succ n ih =>
    intro q k
    rw [pow_succ',Equiv.Perm.mul_apply,ih,h,pow_succ]
    simp only [mul_assoc]

theorem fiber_translation_exponent (p : Equiv.Perm (Q × K)) (t : Q → K)
    (h : ∀ q k, p (q,k)=(q,k*t q)) (n : ℕ) (exponent : ∀ k : K, k^n=1) :
    p^n=1 := by
  apply Equiv.ext
  intro x
  rcases x with ⟨q,k⟩
  rw [fiber_translation_power p t h n,exponent,mul_one]
  rfl

theorem kernel_exponent (p : Equiv.Perm (Q × K))
    (base : ∀ q k, (p (q,k)).1=q)
    (equivariant : ∀ q h k, p (q,h*k)=((p (q,k)).1,h*(p (q,k)).2))
    (n : ℕ) (exponent : ∀ k : K, k^n=1) : p^n=1 :=
  fiber_translation_exponent p (fun q => (p (q,1)).2)
    (kernel_is_fiber_translation p base equivariant) n exponent

theorem generated_kernel_exponent (S : Set (Equiv.Perm (Q × K)))
    (generators : ∀ p ∈ S, p ∈ fiberEquivariant)
    {p : Equiv.Perm (Q × K)} (member : p ∈ Subgroup.closure S)
    (base : ∀ q k, (p (q,k)).1=q)
    (n : ℕ) (exponent : ∀ k : K, k^n=1) : p^n=1 := by
  have hp : p ∈ fiberEquivariant := ((Subgroup.closure_le fiberEquivariant).mpr generators) member
  exact kernel_exponent p base hp n exponent

end Permutations

theorem voltage_kernel_eight {J : Type u} (b : Form J) {Q : Type v}
    (p : Equiv.Perm (Q × GroupOf b))
    (base : ∀ q k, (p (q,k)).1=q)
    (equivariant : ∀ q h k, p (q,h*k)=((p (q,k)).1,h*(p (q,k)).2)) :
    p^8=1 := kernel_exponent p base equivariant 8 (pow_eight b)

theorem generated_voltage_kernel_eight {J : Type u} (b : Form J)
    {Q : Type v} {I : Type w} (σ : I → Equiv.Perm Q) (t : I → Q → GroupOf b)
    {p : Equiv.Perm (Q × GroupOf b)}
    (member : p ∈ Subgroup.closure (Set.range (fun i => voltageStep (σ i) (t i))))
    (base : ∀ q k, (p (q,k)).1=q) : p^8=1 := by
  apply generated_kernel_exponent _ _ member base 8 (pow_eight b)
  intro p hp
  obtain ⟨i,rfl⟩ := hp
  exact voltageStep_equivariant (σ i) (t i)

#print axioms square_of_path
#print axioms pow_eight
#print axioms voltage_kernel_eight
#print axioms voltageStep_mul
#print axioms generated_kernel_exponent
#print axioms generated_voltage_kernel_eight
#print axioms square_of_binary_path
#print axioms path_square_identity_iff
#print axioms square_conjugate
end
end VoltageGroup
