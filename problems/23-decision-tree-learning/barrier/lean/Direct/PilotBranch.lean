import Direct.SliceLevels

/-! One fixing exposes every selected edge when the conflicting pins are avoided. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I]

def Obs (f : (I → Bool) → Bool) (b : Bool) (a : Finset I) : Prop :=
  ∀ x, (∀ i ∈ a, x i = b) → f x = b

def sees (f : (I → Bool) → Bool) (C : Finset I)
    (z : I → Bool) (i : I) : Prop :=
  ∃ x y : I → Bool, (∀ j ∈ C, x j = z j ∧ y j = z j) ∧
    (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

def permits (f : (I → Bool) → Bool) (C : Finset I) (k : ℕ) : Prop :=
  ∀ z S, (∀ i ∈ S, sees f C z i) → Finset.card S ≤ k

variable {f : (I → Bool) → Bool} {P N C : Finset I} {i : I}

theorem edge (p : Obs f true P) (n : Obs f false N)
    (meet : P ∩ N = {i}) (free : i ∉ C)
    (z : I → Bool) (zp : ∀ j ∈ P, j ∈ C → z j = true)
    (zn : ∀ j ∈ N, j ∈ C → z j = false) :
    sees f C z i := by
  let x : I → Bool := fun j => if j ∈ C then z j else decide (j ∈ P)
  let y := Function.update x i false
  have yes : f x = true := by
    apply p
    intro j hj
    by_cases u : j ∈ C
    · simpa [x,u] using zp j hj u
    simp [x,u,hj]
  have no : f y = false := by
    apply n
    intro j hj
    by_cases e : j = i
    · subst j
      simp [y]
    rw [show y j = x j from Function.update_of_ne e ..]
    by_cases u : j ∈ C
    · simpa [x,u] using zn j hj u
    have a : j ∉ P := by
      intro h
      have q := mem_inter.mpr ⟨h,hj⟩
      exact e (mem_singleton.mp (meet ▸ q))
    simp [x,u,a]
  refine ⟨x,y,?_,?_,by simp [yes,no]⟩
  · intro j hj
    have e : j ≠ i := fun h => free (h ▸ hj)
    simp [y,x,hj,Function.update_of_ne,e]
  intro j h
  exact (Function.update_of_ne h ..).symm

def conflicts (S : Finset I) (A B : I → Finset I) :=
  (S.biUnion A) ∩ (S.biUnion B)

variable {S : Finset I} {A B : I → Finset I}

theorem self_conflict (e : ∀ i ∈ S, A i ∩ B i = {i}) :
    S ⊆ conflicts S A B := by
  intro i hi
  have m : i ∈ A i ∩ B i := by rw [e i hi]; simp
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,(mem_inter.mp m).1⟩,
    mem_biUnion.mpr ⟨i,hi,(mem_inter.mp m).2⟩⟩

theorem simultaneous (p : ∀ i ∈ S, Obs f true (A i))
    (n : ∀ i ∈ S, Obs f false (B i))
    (e : ∀ i ∈ S, A i ∩ B i = {i})
    (d : Disjoint C (conflicts S A B)) :
    ∃ z, ∀ i ∈ S, sees f C z i := by
  let z : I → Bool := fun j => decide (j ∈ S.biUnion A)
  refine ⟨z,?_⟩
  intro i hi
  apply edge (p i hi) (n i hi) (e i hi)
  · exact fun u => disjoint_left.mp d u (self_conflict e hi)
  · intro j hj _
    have a := mem_biUnion.mpr (show ∃ i ∈ S, j ∈ A i from ⟨i,hi,hj⟩)
    simp only [z,a,decide_true,decide_false]
  intro j hj h
  have a : j ∉ S.biUnion A := fun m =>
    disjoint_left.mp d h (mem_inter.mpr ⟨m,mem_biUnion.mpr ⟨i,hi,hj⟩⟩)
  simp only [z,a,decide_true,decide_false]

theorem must_hit {k : ℕ} (ok : permits f C k) (many : k < S.card)
    (p : ∀ i ∈ S, Obs f true (A i)) (n : ∀ i ∈ S, Obs f false (B i))
    (e : ∀ i ∈ S, A i ∩ B i = {i}) :
    ∃ j ∈ conflicts S A B, j ∈ C := by
  by_contra h
  have d : Disjoint C (conflicts S A B) :=
    disjoint_left.mpr fun j hj u => h ⟨j,u,hj⟩
  obtain ⟨z,v⟩ := simultaneous p n e d
  exact (Nat.not_le.mpr many) (ok z S v)

end Direct.Pilot
