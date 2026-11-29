import Std

/-!
The support of conjugacy-class multiplication determines the lower central
series as sets of conjugacy classes. The ordinary-character-table formula
for the class multiplication coefficients is an external input to this file.
-/

namespace CharacterTables

universe u v w

/-- The inverse operation, declared locally so this file can use Lean's standard library. -/
class Inv (G : Type v) where
  inv : G → G

local postfix:max "⁻¹" => Inv.inv

/-- The class of the identity, the inverse of a class, and products with
nonzero class multiplication coefficient. -/
structure ClassSupport (C : Type u) where
  identity : C
  inverse : C → C
  product : C → C → C → Prop

/-- Closed class sets are the class sets of normal subgroups in a group
realization. -/
def ClassSupport.Closed {C : Type u} (support : ClassSupport C)
    (classes : C → Prop) : Prop :=
  classes support.identity ∧
    (∀ c, classes c → classes (support.inverse c)) ∧
    ∀ a b c, classes a → classes b → support.product a b c → classes c

/-- The intersection of the closed class sets containing the generators. -/
def ClassSupport.closure {C : Type u} (support : ClassSupport C)
    (generators : C → Prop) (c : C) : Prop :=
  ∀ classes, support.Closed classes → (∀ x, generators x → classes x) → classes c

theorem ClassSupport.closure_closed {C : Type u} (support : ClassSupport C)
    (generators : C → Prop) : support.Closed (support.closure generators) := by
  refine ⟨?_, ?_, ?_⟩
  · intro classes closed _
    exact closed.1
  · intro c hc classes closed includes
    exact closed.2.1 c (hc classes closed includes)
  · intro a b c ha hb hab classes closed includes
    exact closed.2.2 a b c (ha classes closed includes) (hb classes closed includes) hab

theorem ClassSupport.mem_closure {C : Type u} (support : ClassSupport C)
    {generators : C → Prop} {c : C} (hc : generators c) :
    support.closure generators c :=
  fun _ _ includes => includes c hc

/-- The class products (K K^{-1}) contributing to commutators with one
argument in the specified class set. -/
def ClassSupport.commutatorClasses {C : Type u} (support : ClassSupport C)
    (classes : C → Prop) (c : C) : Prop :=
  ∃ k, classes k ∧ support.product k (support.inverse k) c

/-- The series indexed by zero for the whole group, then one step per
commutator subgroup with the whole group. -/
def ClassSupport.lowerCentral {C : Type u} (support : ClassSupport C) :
    Nat → C → Prop
  | 0 => fun _ => True
  | n + 1 => support.closure (support.commutatorClasses (support.lowerCentral n))

/-- The operations of a group used here, together with a labeling of its
conjugacy classes and the interpretation of the class multiplication support. -/
structure Realization {C : Type u} (support : ClassSupport C)
    (G : Type v) [OfNat G 1] [Mul G] [Inv G] where
  label : G → C
  surjective : ∀ c, ∃ a, label a = c
  identity : label 1 = support.identity
  conjugateIdentity : ∀ g : G, g * 1 * g⁻¹ = 1
  mulInverse : ∀ a : G, a * a⁻¹ = 1
  mulEqIdentity : ∀ a b : G, a * b = 1 → b = a⁻¹
  inverse : ∀ a, label (a⁻¹) = support.inverse (label a)
  conjugate : ∀ a b, label a = label b ↔ ∃ g : G, a = g * b * g⁻¹
  product : ∀ a b c, support.product a b c ↔
    ∃ x y : G, label x = a ∧ label y = b ∧ label (x * y) = c

/-- A predicate closed under the subgroup operations and constant on
conjugacy classes. -/
def NormalPredicate {G : Type v} [OfNat G 1] [Mul G] [Inv G] (P : G → Prop) : Prop :=
  P 1 ∧ (∀ x, P x → P (x⁻¹)) ∧ (∀ x y, P x → P y → P (x * y)) ∧
    (∀ x, P x → ∀ g : G, P (g * x * g⁻¹))

/-- One convention for the element commutator ([a,g]). -/
def commutator {G : Type v} [Mul G] [Inv G] (a g : G) : G :=
  a * (g * a⁻¹ * g⁻¹)

/-- The intersection of normal subgroups containing all ([a,g]) with
(a) in the given set. -/
def normalCommutatorClosure {G : Type v} [OfNat G 1] [Mul G] [Inv G]
    (members : G → Prop) (x : G) : Prop :=
  ∀ P, NormalPredicate P →
    (∀ a, members a → ∀ g : G, P (commutator a g)) → P x

variable {C : Type u} {support : ClassSupport C} {G : Type v}
  [OfNat G 1] [Mul G] [Inv G] (realization : Realization support G)

theorem Realization.closed_lift {classes : C → Prop} (closed : support.Closed classes) :
    NormalPredicate (fun x => classes (realization.label x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change classes (realization.label 1)
    rw [realization.identity]
    exact closed.1
  · intro x hx
    rw [realization.inverse]
    exact closed.2.1 _ hx
  · intro x y hx hy
    exact closed.2.2 _ _ _ hx hy ((realization.product _ _ _).mpr
      ⟨x, y, rfl, rfl, rfl⟩)
  · intro x hx g
    have sameClass := (realization.conjugate (g * x * g⁻¹) x).mpr ⟨g, rfl⟩
    simpa only [sameClass] using hx

theorem Realization.closed_project {P : G → Prop} (normal : NormalPredicate P) :
    support.Closed (fun c => ∃ x, P x ∧ realization.label x = c) := by
  refine ⟨⟨1, normal.1, realization.identity⟩, ?_, ?_⟩
  · rintro c ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, normal.2.1 x hx, realization.inverse x⟩
  · rintro a b c ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ product
    obtain ⟨x', y', sameX, sameY, hxy⟩ := (realization.product _ _ _).mp product
    obtain ⟨g, rfl⟩ := (realization.conjugate x' x).mp sameX
    obtain ⟨h, rfl⟩ := (realization.conjugate y' y).mp sameY
    exact ⟨_, normal.2.2.1 _ _ (normal.2.2.2 x hx g) (normal.2.2.2 y hy h), hxy⟩

theorem Realization.commutatorClasses_iff {classes : C → Prop} {c : C} :
    support.commutatorClasses classes c ↔
      ∃ a : G, classes (realization.label a) ∧
        ∃ g : G, realization.label (commutator a g) = c := by
  constructor
  · rintro ⟨k, hk, product⟩
    obtain ⟨a, b, rfl, hb, hab⟩ := (realization.product _ _ _).mp product
    rw [← realization.inverse] at hb
    obtain ⟨g, rfl⟩ := (realization.conjugate b (a⁻¹)).mp hb
    exact ⟨a, hk, g, hab⟩
  · rintro ⟨a, ha, g, rfl⟩
    have sameClass :=
      (realization.conjugate (g * a⁻¹ * g⁻¹) (a⁻¹)).mpr ⟨g, rfl⟩
    exact ⟨_, ha, (realization.product _ _ _).mpr
      ⟨a, g * a⁻¹ * g⁻¹, rfl, sameClass.trans (realization.inverse a), rfl⟩⟩

/-- Class support computes the classes in the relative normal commutator
subgroup. In a group, commutators with one argument in a normal subgroup
are already closed under simultaneous conjugation, so their subgroup
closure and normal subgroup closure agree. -/
theorem Realization.closure_commutatorClasses_iff {classes : C → Prop} {x : G} :
    support.closure (support.commutatorClasses classes) (realization.label x) ↔
      normalCommutatorClosure (fun a => classes (realization.label a)) x := by
  constructor
  · intro h P normal contains
    have hx : ∃ y, P y ∧ realization.label y = realization.label x := by
      apply h _ (realization.closed_project normal)
      intro c hc
      obtain ⟨a, ha, g, hg⟩ := (realization.commutatorClasses_iff).mp hc
      exact ⟨_, contains a ha g, hg⟩
    obtain ⟨y, hy, sameClass⟩ := hx
    obtain ⟨g, rfl⟩ := (realization.conjugate x y).mp sameClass.symm
    exact normal.2.2.2 y hy g
  · intro h classes' closed contains
    apply h _ (realization.closed_lift closed)
    intro a ha g
    exact contains _ ((realization.commutatorClasses_iff).mpr ⟨a, ha, g, rfl⟩)

def groupLowerCentral (G : Type v) [OfNat G 1] [Mul G] [Inv G] :
    Nat → G → Prop
  | 0 => fun _ => True
  | n + 1 => normalCommutatorClosure (groupLowerCentral G n)

theorem Realization.lowerCentral_iff (n : Nat) (x : G) :
    support.lowerCentral n (realization.label x) ↔ groupLowerCentral G n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [ClassSupport.lowerCentral, realization.closure_commutatorClasses_iff]
    have sameMembers :
        (fun a => support.lowerCentral n (realization.label a)) =
          groupLowerCentral G n := funext fun a => propext (ih a)
    rw [sameMembers, groupLowerCentral]

theorem Realization.label_identity_iff (x : G) :
    realization.label x = support.identity ↔ x = 1 := by
  rw [← realization.identity, realization.conjugate]
  constructor
  · rintro ⟨g, rfl⟩
    exact realization.conjugateIdentity g
  · rintro rfl
    exact ⟨1, (realization.conjugateIdentity 1).symm⟩

include realization


/-- The inverse of a class comes from multiplication support and the
identity class. -/
theorem Realization.inverse_iff (a b : C) :
    support.product a b support.identity ↔ support.inverse a = b := by
  constructor
  · intro h
    obtain ⟨x, y, rfl, rfl, hxy⟩ := (realization.product _ _ _).mp h
    have hy := realization.mulEqIdentity x y ((realization.label_identity_iff _).mp hxy)
    rw [hy, realization.inverse]
  · rintro rfl
    obtain ⟨x, rfl⟩ := realization.surjective a
    refine (realization.product _ _ _).mpr ⟨x, x⁻¹, rfl, realization.inverse x, ?_⟩
    rw [realization.mulInverse, realization.identity]

/-- Realizations of the same support agree on whether any specified lower
central term is trivial. -/
theorem Realization.lowerCentral_trivial_iff (n : Nat) :
    (∀ x, groupLowerCentral G n x → x = 1) ↔
      (∀ c, support.lowerCentral n c → c = support.identity) := by
  constructor
  · intro h c hc
    obtain ⟨x, rfl⟩ := realization.surjective c
    exact (realization.label_identity_iff x).mpr (h x ((realization.lowerCentral_iff n x).mp hc))
  · intro h x hx
    exact (realization.label_identity_iff x).mp (h _ ((realization.lowerCentral_iff n x).mpr hx))

/-- If the identity class and multiplication support match under a common
labeling, the corresponding lower central terms are trivial together. -/
theorem Realization.lowerCentral_transport
    {other : ClassSupport C} {H : Type w} [OfNat H 1] [Mul H] [Inv H]
    (second : Realization other H)
    (sameIdentity : support.identity = other.identity)
    (sameProduct : ∀ a b c, support.product a b c ↔ other.product a b c)
    (n : Nat) :
    (∀ x, groupLowerCentral G n x → x = 1) ↔
    (∀ y, groupLowerCentral H n y → y = 1) := by
  have sameInverse : support.inverse = other.inverse := by
    funext a
    apply Eq.symm
    apply (second.inverse_iff a (support.inverse a)).mp
    rw [← sameIdentity, ← sameProduct]
    exact (realization.inverse_iff a (support.inverse a)).mpr rfl
  have sameProductFunction : support.product = other.product :=
    funext fun a => funext fun b => funext fun c => propext (sameProduct a b c)
  have sameSupport : support = other := by
    cases support
    cases other
    simp_all
  subst other
  exact (realization.lowerCentral_trivial_iff n).trans (second.lowerCentral_trivial_iff n).symm

end CharacterTables
