import Direct.NormalForm
import Direct.Thickness

/-!
The prediction zero may be supported by an arbitrary union of subcubes.
Counting a whole changed-coordinate set, including coordinates already
fixed by a particular clause, avoids a factor for the number of clauses.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Windows
variable {I J : Type} [DecidableEq I] [Fintype I] {T D : ℕ}

/-- The possible sets of changes are indexed independently of the clauses.
The coordinates in the chosen set that have already been pinned are exempt. -/
structure Forcing (J : Type) (f bad : Input I → Prop) (T D : ℕ) where
  locus : J → Finset I
  cost : ∀ j, (locus j).card ≤ T
  find : ∀ S : Finset I, S.card < D → ∃ j : J,
    ∀ x : Input I, (∀ i ∈ locus j, i ∉ S → x i = true) → f x ∨ bad x

variable {f bad : Input I → Prop}

omit [Fintype I] in
theorem Forcing.covered (h : Forcing J f bad T D) : Covered f bad T D := by
  intro S small
  obtain ⟨j,valid⟩ := h.find S small
  refine ⟨h.locus j \ S,(card_le_card sdiff_subset).trans (h.cost j),
    fun _ a => (mem_sdiff.mp a).2,?_⟩
  exact fun x e => valid x (fun i p q => e i (mem_sdiff.mpr ⟨p,q⟩))

def liftOn (S : Finset I) (E : Input I → Prop) (x : Input I) :=
  ∃ y : Input I, E y ∧ ∀ i ∉ S, y i = x i

theorem mass_liftOn (S : Finset I) (E : Input I → Prop) :
    mass (liftOn S E) ≤ mass E * 2^S.card := by
  let A := univ.filter (liftOn S E)
  let B := univ.filter E
  have avail : ∀ x : A, ∃ y : B, ∀ i ∉ S, y.val i = x.val i := by
    intro x
    obtain ⟨y,hy,eq⟩ := (mem_filter.mp x.property).2
    exact ⟨⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩,eq⟩
  choose witness spec using avail
  let enc : A → B × (S → Bool) := fun x => (witness x,fun i => x.val i)
  have inj : Function.Injective enc := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases mem : i ∈ S
    · exact congrFun (congrArg Prod.snd h) ⟨i,mem⟩
    have eq : witness x = witness y := congrArg Prod.fst h
    exact (spec x i mem).symm.trans ((congrFun (congrArg Subtype.val eq) i).trans (spec y i mem))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,A,B,mass]
    using Fintype.card_le_of_injective enc inj

theorem Rare.inflated {d : ℕ} {E : Input I → Prop} (h : Rare E (d+T))
    {S : Finset I} (cap : S.card ≤ T) : Rare (liftOn S E) d := by
  have scale := Nat.mul_le_mul_left (mass E) (Nat.pow_le_pow_right (by decide : 0 < 2) cap)
  apply le_trans (Nat.mul_le_mul_left _ ((mass_liftOn S E).trans scale))
  unfold Rare at h
  rw [pow_add] at h
  exact le_trans (le_of_eq (by ac_rfl : 2^d*(mass E*2^T) = 2^d*2^T*mass E)) h

/-- All points with some short subcube on which every positive is
an error. No restrictions on the number of such subcubes. -/
def sheltered (f E : Input I → Prop) (D : ℕ) (x : Input I) :=
  ∃ S : Finset I, S.card < D ∧ ∀ y, Agrees S y x → f y → E y

theorem Forcing.sheltered_rare [Fintype J] (h : Forcing J f bad T D)
    {d c : ℕ} (card : Fintype.card J ≤ 2^c)
    {E : Input I → Prop} (err : Rare E (d+c+T+1)) (tiny : Rare bad (d+c+T+1)) :
    Rare (sheltered f E D) d := by
  let loss := fun y => E y ∨ bad y
  refine Rare.any (fun j => liftOn (h.locus j) loss) ?_ card
    (fun j => (err.union tiny).inflated (h.cost j))
  rintro x ⟨S,small,wrong⟩
  obtain ⟨j,good⟩ := h.find S small
  let y := fun i => if i ∈ h.locus j \ S then true else x i
  have agree : Agrees S y x := fun _ p => if_neg fun a => (mem_sdiff.mp a).2 p
  refine ⟨j,y,?_,fun _ n => if_neg (fun a => n (mem_sdiff.mp a).1)⟩
  exact (good y (fun _ p q => if_pos (mem_sdiff.mpr ⟨p,q⟩))).imp_left (wrong y agree)

end Direct.Windows
