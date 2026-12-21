import Direct.CompareLeaf

/-! All signed minterms inject into the ordinary comparator leaves. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def minimal (f : Labels I) (b : Bool) (S : Finset I) : Prop :=
  phase f b S ∧ ∀ E, E ⊆ S → phase f b E → S ⊆ E

def witness (f : Labels I) (p : Bool × Finset I) : Prop := minimal f p.1 p.2

def extremal (p : Bool × Finset I) := favorable p.1 p.2

theorem inject_terms {f : Labels I} {t : DT I} (tree : realizes t f)
    {p q : Bool × Finset I} (u : witness f p) (v : witness f q)
    (eq : addr (extremal p) t = addr (extremal q) t) : p = q := by
  rcases p with ⟨a,S⟩
  rcases q with ⟨b,T⟩
  change minimal f a S at u
  change minimal f b T at v
  change addr (favorable a S) t = addr (favorable b T) t at eq
  have x := (realizes_both tree _ _).mpr u.1
  have y := (realizes_both tree _ _).mpr v.1
  have side : a = b := x.symm.trans
    ((addr_run (z := favorable b T) eq (fun _ e => e.symm)).1.trans y)
  subst b
  have mid := (addr_run eq (meet_between a S T)).1
  have keep := (realizes_both tree a (S∩T)).mp (mid.symm.trans x)
  have st := (u.2 _ inter_subset_left keep).trans inter_subset_right
  have ts := (v.2 _ inter_subset_right keep).trans inter_subset_left
  rw [Subset.antisymm st ts]

def terms (f : Labels I) := univ.filter (witness f)

theorem terms_bound {f : Labels I} {t : DT I} (tree : realizes t f) :
    (terms f).card ≤ t.leaves := by
  let a := fun p : Bool × Finset I => addr (extremal p) t
  have e : (terms f).card ≤ (range t.leaves).card := by
    apply card_le_card_of_injOn a
    · exact fun _ _ => mem_range.mpr (addr_lt _ _)
    intro p hp q hq
    exact inject_terms tree (mem_filter.mp hp).2 (mem_filter.mp hq).2
  simpa only [card_range] using e

/-- On any positive set there is an inclusion-minimal positive subset. -/
theorem shrink {f : Labels I} {b : Bool} {S : Finset I} (h : phase f b S) :
    ∃ C, C ⊆ S ∧ minimal f b C := by
  let opts := S.powerset.filter (phase f b)
  obtain ⟨C,m,small⟩ := exists_min_image opts Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨sub,v⟩ := mem_filter.mp m
  have le := mem_powerset.mp sub
  refine ⟨C,le,v,?_⟩
  intro E e p
  have eq := eq_of_subset_of_card_le e
    (small _ (mem_filter.mpr ⟨mem_powerset.mpr (e.trans le),p⟩))
  rw [eq]

end Direct.Compare
