import Direct.BudgetScreen
import Direct.BudgetSets

/-! Injecting observed classes into classes of the true gate. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {K : Bool → Set (Set I)} {G : Bool → Set J → Prop}
    {e : I → J} {z : Bool → Set J}

/-- The screen inspects only the two stored families. -/
def Filled [DecidableEq I] (K : Bool → Set (Set I)) : Prop :=
  ∀ d a b, ∀ r ∈ K d,
    (∃ t ∈ K d, t ⊆ exchange a b '' r) ∨
    (∃ t ∈ K (!d), Disjoint t (exchange a b '' r))

theorem from_opposite (checked : Filled K)
    {H : Bool → Set I → Prop}
    (forced : ∀ d s, H d s → ∀ t ∈ K (!d), ¬ Disjoint t s)
    (d : Bool) : Screen (H d) (K d) := by
  intro a b r hr val
  apply (checked d a b r hr).resolve_right
  rintro ⟨t,ht,q⟩
  exact forced d _ val t ht q

variable {U V : Type} {seen : I → U} {real : J → V} {pick : U → I}

/-- Classes are specified by the two defining implications needed for
representatives. They can have slots with different costs. -/
theorem class_injection
    (inj : Function.Injective e)
    (rows : ∀ d, ∀ r ∈ K d, MinRow (G d ∘ pinRows e (z d)) r)
    (checked : Filled K)
    (forced : ∀ d s, G d (pinRows e (z d) s) → ∀ t ∈ K (!d), ¬ Disjoint t s)
    (trueClass : ∀ i j, real i = real j → ∀ d, SymmetricRows (G d) i j)
    (seenClass : ∀ i j, (∀ d, SymmetricRows (· ∈ K d) i j) → seen i = seen j)
    (rep : ∀ u, seen (pick u) = u) :
    Function.Injective (fun u => real (e (pick u))) := by
  intro u v h
  have eq : seen (pick u) = seen (pick v) := by
    apply seenClass
    intro d
    apply pivot_row inj (z d) (rows d)
    · exact from_opposite checked (H := fun c => G c ∘ pinRows e (z c)) forced d
    · exact trueClass _ _ h d
  simpa only [rep] using eq

omit [DecidableEq I] [DecidableEq J] in
theorem budget_classes (obs : Finset U) (orig : Finset V) (b : ℕ)
    (w : U → ℕ) (p : V → ℕ) (price : J → ℕ) (charge : I → ℕ)
    (inj : Function.Injective (fun u => real (e (pick u))))
    (inside : ∀ u ∈ obs, real (e (pick u)) ∈ orig)
    (least : ∀ j, p (real j) ≤ price j)
    (under : ∀ i, price (e i) ≤ 7 * charge i)
    (attain : ∀ u, w u = charge (pick u)) :
    (sets obs w b).card ≤ (sets orig p (7*b)).card := by
  apply send_sets inj inside
  intro i _
  rw [attain]
  exact (least _).trans (under _)

end Direct.Budget
