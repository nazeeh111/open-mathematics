import Direct.Cylinders

/-! Counting the long clauses which must still fire, even if an
unbounded number of overlapping shorter clauses is also available. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Windows
variable {I J Q : Type} [DecidableEq I] [Fintype I] [Fintype J] [Fintype Q]
  {T D : ℕ} {f bad : Input I → Prop}

def falsifies (terms : Q → Finset I) (bits : Q → Input I) (x : Input I) :=
  ∃ i, Agrees (terms i) x (bits i)

def shortClause (D : ℕ) (terms : Q → Finset I) (bits : Q → Input I) (x : Input I) :=
  ∃ i, (terms i).card < D ∧ Agrees (terms i) x (bits i)

def longClause (D : ℕ) (terms : Q → Finset I) (bits : Q → Input I) (x : Input I) :=
  ∃ i, D ≤ (terms i).card ∧ Agrees (terms i) x (bits i)

def disagreement (f : Input I → Prop) (terms : Q → Finset I) (bits : Q → Input I)
    (x : Input I) := ¬(f x ↔ ¬falsifies terms bits x)

omit [Fintype Q] [DecidableEq I] [Fintype I] in
theorem cheap (terms : Q → Finset I) (bits : Q → Input I)
    {x : Input I} (h : shortClause D terms bits x) :
    sheltered f (disagreement f terms bits) D x := by
  obtain ⟨i,sz,active⟩ := h
  refine ⟨_,sz,?_⟩
  intro y a fy ok
  exact ok.mp fy ⟨i,fun p hp => (a p hp).trans (active p hp)⟩

theorem clause_mass (terms : Q → Finset I) (bits : Q → Input I) (D : ℕ) :
    mass (longClause D terms bits) * 2^D ≤ Fintype.card Q * Fintype.card (Input I) := by
  let A := fun i => univ.filter fun x => D ≤ (terms i).card ∧ Agrees (terms i) x (bits i)
  have sub : univ.filter (longClause D terms bits) ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨i,p⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  have cap : ∀ i, (A i).card * 2^D ≤ Fintype.card (Input I) := by
    intro i
    by_cases large : D ≤ (terms i).card
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) large)).trans
        (pinned_bound (A i) (terms i) (bits i) (fun _ h => (mem_filter.mp h).2.2))
    simp [A,large]
  have all := sum_le_sum (s := univ) (fun i _ => cap i)
  rw [← sum_mul,sum_const,nsmul_eq_mul,card_univ] at all
  exact (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans all

theorem clause_thickness (force : Forcing J f bad T D)
    (balanced : mass f * 2 = Fintype.card (Input I))
    {c : ℕ} (size : Fintype.card J ≤ 2^c) (tiny : Rare bad (4+c+T+1))
    (terms : Q → Finset I) (bits : Q → Input I)
    (err : Rare (disagreement f terms bits) (4+c+T+1)) :
    Rare (shortClause D terms bits) 4 ∧
    Fintype.card (Input I) ≤ 4 * mass (longClause D terms bits) ∧
    2^D ≤ 4 * Fintype.card Q := by
  let E := disagreement f terms bits
  let S := shortClause D terms bits
  let L := longClause D terms bits
  have small : Rare S 4 := (force.sheltered_rare size err tiny).weaken le_rfl
    (fun _ h => cheap terms bits h)
  have few : Rare E 4 := err.weaken (by omega) fun _ h => h
  have subset : mass (fun x => ¬f x) ≤ mass E + (mass S + mass L) := by
    refine le_trans ?_ ((plus_mass E _).trans (Nat.add_le_add_left (plus_mass S L) _))
    apply lower_mass
    intro x zero
    by_cases e : E x
    · exact Or.inl e
    right
    have on : falsifies terms bits x := by
      by_contra off
      exact e (fun same => zero (same.mpr off))
    obtain ⟨i,hit⟩ := on
    exact (lt_or_ge (terms i).card D).imp (fun a => ⟨i,a,hit⟩) (fun a => ⟨i,a,hit⟩)
  have total := split_mass f
  have quarter : Fintype.card (Input I) ≤ 4 * mass L := by
    unfold Rare at small few
    omega
  refine ⟨small,quarter,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Input I))
  calc
    _ ≤ 2^D * (4 * mass L) := Nat.mul_le_mul_left _ quarter
    _ = 4 * (mass L * 2^D) := by ac_rfl
    _ ≤ 4 * (Fintype.card Q * Fintype.card (Input I)) :=
      Nat.mul_le_mul_left 4 (clause_mass terms bits D)
    _ = _ := (Nat.mul_assoc _ _ _).symm

end Direct.Windows
