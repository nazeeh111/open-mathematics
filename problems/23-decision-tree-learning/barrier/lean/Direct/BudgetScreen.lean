import Direct.BudgetSwitch

/-! Checking images of listed primes on logical coordinates. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Budget
set_option maxHeartbeats 510000

variable {I : Type} [DecidableEq I] {F : Set I → Prop} {K : Set (Set I)}
    {a b : I}

def MinRow (F : Set I → Prop) (r : Set I) : Prop :=
  F r ∧ ∀ t ⊆ r, F t → t = r

theorem exchange_min (h : SymmetricRows F a b) {r : Set I} (m : MinRow F r) :
    MinRow F (exchange a b '' r) := by
  refine ⟨h r m.1,?_⟩
  intro t sub ht
  have e := image_involution _ (exchange_inv a b)
  have u : exchange a b '' t ⊆ r :=
    (Set.image_mono sub).trans (e r).le
  have v := m.2 _ u (h t ht)
  exact (e t).symm.trans (congrArg (fun z => exchange a b '' z) v)

/-- For each image of a listed row, its extreme either violates the
sign or contains a listed row. No completeness is required. -/
def Screen [DecidableEq I] (F : Set I → Prop) (K : Set (Set I)) : Prop :=
  ∀ a b, ∀ r ∈ K, F (exchange a b '' r) →
    ∃ t ∈ K, t ⊆ exchange a b '' r

theorem recover_swap (rows : ∀ r ∈ K, MinRow F r) (test : Screen F K)
    (h : SymmetricRows F a b) :
    SymmetricRows (· ∈ K) a b := by
  intro r hr
  have m := exchange_min h (rows r hr)
  obtain ⟨t,mem,sub⟩ := test a b r hr m.1
  exact (m.2 t sub (rows t mem).1) ▸ mem

variable {J : Type} [DecidableEq J]

theorem pivot_row {e : I → J} (inj : Function.Injective e) (z : Set J)
    {G : Set J → Prop}
    (rows : ∀ r ∈ K, MinRow (G ∘ pinRows e z) r)
    (test : Screen (G ∘ pinRows e z) K)
    (h : SymmetricRows G (e a) (e b)) :
    SymmetricRows (· ∈ K) a b :=
  recover_swap rows test (section_symmetry inj z a b h)

end Direct.Budget
