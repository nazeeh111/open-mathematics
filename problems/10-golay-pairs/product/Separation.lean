import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Hom.Basic

/-! Reading a finite Laurent sum after substituting a block power.
All endomorphisms act on the coefficient vectors of the inner polynomials.
Over the binary field, additive maps are linear. The argument works for
an arbitrary additive commutative group. -/
namespace ProductSeparation
variable {V : Type*} [AddCommGroup V]
set_option maxHeartbeats 1200000

def power (f : V →+ V) : ℕ → V →+ V
  | 0 => AddMonoidHom.id V
  | n+1 => f.comp (power f n)

private theorem fixed (f : V →+ V) (x : V) (h : f x=x) (n : ℕ) :
    power f n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (power f n x) = x
    rw [ih,h]

private theorem commute {A B : V →+ V} (sum : ∀ x, A x+B x=x) (x : V) :
    A (B x)=B (A x) := by
  apply (add_left_inj (A (A x))).mp
  have h := congrArg A (sum x)
  rw [map_add] at h
  rw [add_comm,h,add_comm, sum]

private theorem powers_commute {A B : V →+ V} (sum : ∀ x, A x+B x=x)
    (p q : ℕ) (x : V) : power A p (power B q x) = power B q (power A p x) := by
  have one (z : V) : A (power B q z) = power B q (A z) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      change A (B (power B q z)) = B (power B q (A z))
      rw [commute sum,ih]
  induction p with
  | zero => rfl
  | succ p ih =>
    change A (power A p (power B q x)) = power B q (A (power A p x))
    rw [ih,one]

private theorem advance {A B : V →+ V} (sum : ∀ x, A x+B x=x)
    (u : ℕ → V) (rel : ∀ i, A (u i) = B (u (i+1))) (p i : ℕ) :
    power A p (u i) = power B p (u (i+p)) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change A (power A p (u i)) = B (power B p (u (i+p+1)))
    rw [ih]
    calc
      _ = power B p (A (u (i+p))) := powers_commute sum 1 p _
      _ = power B p (B (u (i+p+1))) := by rw [rel]
      _ = _ := by
        have same (n : ℕ) (x : V) : power B n (B x) = B (power B n x) := by
          induction n with
          | zero => rfl
          | succ n ih =>
            change B (power B n (B x)) = B (B (power B n x))
            rw [ih]
        exact same p _

def separates (u v : ℕ → V) : Prop :=
  ∀ f : V →+ V, (∀ i, f (u (i+1))=0) → (∀ i, f (v i)=0) → f (u 0)=0

/-- A projection which isolates the first noncentral coefficient would
give a forbidden one-step term. -/
theorem no_positive {A B : V →+ V} (sum : ∀ x, A x+B x=x)
    (u v : ℕ → V) (forward : ∀ i, A (u i) = B (u (i+1)))
    (backward : ∀ i, B (v i) = A (v (i+1)))
    (a b : ℕ) (finite_u : ∀ i, a ≤ i → u i = 0)
    (finite_v : ∀ i, b ≤ i → v i = 0)
    (gap : separates u v) : ∀ i, u i=0 := by
  induction a with
  | zero => exact fun i => finite_u i (Nat.zero_le i)
  | succ a ih =>
    have last : B (u a) = u a := by
      have e := sum (u a)
      rw [forward,finite_u (a+1) le_rfl,map_zero,zero_add] at e
      exact e
    let f := (power B b).comp (power A a)
    have rest (i : ℕ) : f (u (i+1)) = 0 := by
      change power B b (power A a (u (i+1))) = 0
      rw [advance sum u forward,finite_u _ (by omega),map_zero,map_zero]
    have opposite (i : ℕ) : f (v i) = 0 := by
      change power B b (power A a (v i)) = 0
      have rev : ∀ x, B x + A x = x := fun x => (add_comm _ _).trans (sum x)
      rw [←powers_commute sum,advance rev v backward,finite_v _ (by omega),map_zero,map_zero]
    have hit := gap f rest opposite
    change power B b (power A a (u 0)) = 0 at hit
    rw [advance sum u forward,Nat.zero_add,fixed _ _ last,fixed _ _ last] at hit
    apply ih
    intro i hi
    by_cases e : i=a
    · rw [e,hit]
    · exact finite_u i (by omega)

theorem two_sided {A B : V →+ V} (sum : ∀ x, A x+B x=x)
    (u v : ℕ → V) (forward : ∀ i, A (u i) = B (u (i+1)))
    (backward : ∀ i, B (v i) = A (v (i+1)))
    (a b : ℕ) (finite_u : ∀ i, a ≤ i → u i = 0)
    (finite_v : ∀ i, b ≤ i → v i = 0)
    (right : separates u v) (left : separates v u) : (∀ i, u i=0) ∧ (∀ i, v i=0) :=
  ⟨no_positive sum u v forward backward a b finite_u finite_v right,
   no_positive (fun x => (add_comm _ _).trans (sum x)) v u backward forward b a
     finite_v finite_u left⟩

#print axioms two_sided
end ProductSeparation
