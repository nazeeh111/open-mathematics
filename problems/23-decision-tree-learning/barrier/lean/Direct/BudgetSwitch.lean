import Direct.BudgetTree

/-! Moving a swap through a pivotal restriction of the logical gate. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I J : Type}

def exchange [DecidableEq I] (a b x : I) : I :=
  if x = a then b else if x = b then a else x

theorem exchange_inv [DecidableEq I] (a b : I) :
    Function.Involutive (exchange a b) := by
  intro x
  by_cases h : x = a
  · subst x
    by_cases e : b = a <;> simp [exchange,e]
  by_cases k : x = b
  · subst x
    simp [exchange,h]
  simp [exchange,h,k]

theorem exchange_transport [DecidableEq I] [DecidableEq J]
    {e : I → J} (inj : Function.Injective e) (a b x : I) :
    exchange (e a) (e b) (e x) = e (exchange a b x) := by
  simp only [exchange, inj.eq_iff, apply_ite e]

theorem image_involution (p : I → I) (rev : Function.Involutive p) (S : Set I) :
    p '' (p '' S) = S := by
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rwa [rev z]
  · intro h
    exact ⟨p x,⟨x,h,rfl⟩,rev x⟩

/-- A pivotal restriction of a gate with the omitted slots fixed. -/
def pinRows (e : I → J) (outside : Set J) (S : Set I) : Set J :=
  (e '' S) ∪ (outside \ Set.range e)

theorem move_pins [DecidableEq I] [DecidableEq J]
    {e : I → J} (inj : Function.Injective e) (outside : Set J)
    (a b : I) (S : Set I) :
    exchange (e a) (e b) '' pinRows e outside S =
      pinRows e outside (exchange a b '' S) := by
  let q := exchange (e a) (e b)
  have fixed (y : J) (m : y ∈ outside \ Set.range e) : q y = y := by
    have u : y ≠ e a := fun h => m.2 ⟨a,h.symm⟩
    have v : y ≠ e b := fun h => m.2 ⟨b,h.symm⟩
    simp [q,exchange,u,v]
  ext y
  constructor
  · rintro ⟨z,(⟨x,hx,rfl⟩|hz),rfl⟩
    · exact Or.inl ⟨exchange a b x,⟨x,hx,rfl⟩,(exchange_transport inj a b x).symm⟩
    · change q z ∈ _
      rw [fixed z hz]
      exact Or.inr hz
  · rintro (⟨_,⟨x,hx,rfl⟩,rfl⟩|hy)
    · exact ⟨e x,Or.inl ⟨x,hx,rfl⟩,exchange_transport inj a b x⟩
    · exact ⟨y,Or.inr hy,fixed y hy⟩

def SymmetricRows [DecidableEq I] (F : Set I → Prop) (a b : I) : Prop :=
  ∀ r, F r → F (exchange a b '' r)

theorem section_symmetry [DecidableEq I] [DecidableEq J] {F : Set J → Prop}
    {e : I → J} (inj : Function.Injective e) (outside : Set J) (a b : I)
    (h : SymmetricRows F (e a) (e b)) :
    SymmetricRows (F ∘ pinRows e outside) a b := by
  intro r t
  simpa only [Function.comp_apply,move_pins inj] using h (pinRows e outside r) t

end Direct.Budget
