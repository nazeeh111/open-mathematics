import Direct.SectionEdgePattern
import Direct.SectionSpliceCert

/-!
# Starting a trial from target labels

A pivotal setting of one logical position can be realized by writing
only the private inputs of all other gates. Every input of that gate is
therefore relevant to the target. The same two-path sample supplies a
starting edge for every relevant input.
-/

open Finset UniformBarrier
namespace Direct.Section.Edge
open Splice Skip

variable {I J A : Type} [DecidableEq I] {f : Event I} {v : I} {n d b Δ : ℕ}
    {V : Fin n → Input I} {T : A → Tape I} {order : List I}
    {B : J → Finset I} {G : J → Event I} {H : Event J} {j : J}

def firstEdge (V : Fin n → Input I) (f : Event I) (v : I) :=
  (List.ofFn V).find? (edge f v)

def run (V : Fin n → Input I) (f : Event I) (v : I) (z : Tape I) (order : List I) :=
  (firstEdge V f v).map fun x => trial f v z x order

theorem firstEdge_exact (words : Universal V (2*d)) (c : Certified f d) :
    (∃ x, firstEdge V f v = some x ∧ edge f v x = true) ↔ Essential f v := by
  refine ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, ?_⟩
  intro used
  rw [two_mul] at words
  obtain ⟨a, ha⟩ := (words.hit (c.edge v)).mpr used
  unfold firstEdge
  cases h : (List.ofFn V).find? (edge f v) with
  | some x => exact ⟨x, rfl, List.find?_some h⟩
  | none =>
    have mem : V a ∈ List.ofFn V := List.mem_ofFn.mpr ⟨a, rfl⟩
    exact ((List.find?_eq_none.mp h _ mem) ha).elim

theorem Realizes.private_bit (r : Realizes B G H f) (j : J) :
    ∃ v, Depth.exclusive B j v := by
  by_contra empty
  have all (b : Bool) : G j (fun _ => false) = b :=
    r.force j b _ fun i ex => (empty ⟨i, ex⟩).elim
  exact Bool.noConfusion ((all false).symm.trans (all true))

variable [DecidableEq J] [Fintype J]

theorem Realizes.essential (r : Realizes B G H f) (used : Essential H j)
    (mem : v ∈ B j) : Essential f v := by
  obtain ⟨y, yes⟩ := used
  let p := univ.filter fun k => y k = true
  have rule (u : Input I) : f (splice (B j) u (command B p)) = G j u := by
    rw [r.comp]
    refine Eq.trans ?_ (logical_id r.outer (edge_iff.mp yes) (G j u))
    apply congrArg H
    funext k
    by_cases eq : k = j
    · subst k
      rw [Splice.pin, if_pos rfl]
      exact r.uses j _ _ fun i hi => by simp [splice, hi]
    rw [Splice.pin, if_neg eq]
    apply r.force
    intro i ex
    have out : i ∉ B j := fun hi => eq (ex.2 j hi).symm
    simp [splice, out, command_eq p ex, p]
  exact essential_of_section rule (r.relevant j v mem)

theorem Realizes.support_eq [Fintype I] (r : Realizes B G H f)
    (used : ∀ j, Essential H j) : support f = univ.biUnion B := by
  ext i
  rw [mem_support, mem_biUnion]
  constructor
  · rintro ⟨x, yes⟩
    by_contra missing
    apply edge_iff.mp yes
    rw [r.comp, r.comp]
    apply congrArg H
    funext k
    have off : i ∉ B k := fun hi => missing ⟨k, mem_univ _, hi⟩
    rw [pin_outside r.uses off, pin_outside r.uses off]
  rintro ⟨k, _, hi⟩
  exact r.essential (used k) hi

theorem Realizes.support_bound [Fintype I] (r : Realizes B G H f)
    (used : ∀ j, Essential H j) (width : ∀ k, (B k).card ≤ b) :
    (support f).card ≤ b * Fintype.card J := by
  rw [r.support_eq used]
  refine card_biUnion_le.trans ((sum_le_sum fun k _ => width k).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Nat.mul_comm]

/-- One index and one subcube of tapes work for the actual first edge
found by the learner. The subcube may depend on the starting sample. -/
theorem Realizes.good_trials (r : Realizes B G H f) (used : Essential H j)
    (c : Certified f d) (words : Universal V (2*d)) (all : ∀ i, i ∈ order) :
    ∃ v, Depth.exclusive B j v ∧ ∃ w : Tape I, ∀ z, Agrees (positions B j) z w →
      ∃ F, run V f v z order = some F ∧ Exposes f (G j) (B j) F := by
  obtain ⟨v, ex⟩ := r.private_bit j
  obtain ⟨x, found, start⟩ := (firstEdge_exact words c).mpr (r.essential used ex.1)
  obtain ⟨w, ok⟩ := prescription B G j x
  exact ⟨v, ex, w, fun z agree =>
    ⟨_, by simp [run, found], (ok z agree).exposes r ex start all⟩⟩

/-- A single deterministic pair of universal families suffices for all
essential logical slots. There is no lower bound on pivotal frequency. -/
theorem Realizes.cover (r : Realizes B G H f) (used : Essential H j)
    (c : Certified f d) (words : Universal V (2*d)) (all : ∀ i, i ∈ order)
    (width : ∀ k, (B k).card ≤ b) (few : (neighbors B j).card ≤ Δ)
    (tapes : Universal T (strength b Δ)) :
    ∃ v a F, run V f v (T a) order = some F ∧ Exposes f (G j) (B j) F := by
  obtain ⟨v, _, w, ok⟩ := r.good_trials used c words all
  obtain ⟨a, ha⟩ := tapes _ (positions_bound width few) w
  exact ⟨v, a, ok _ ha⟩

end Direct.Section.Edge
