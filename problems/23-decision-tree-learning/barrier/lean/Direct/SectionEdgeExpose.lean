import Direct.SectionEdge

/-!
# The final edge exposes the original gate

At the face actually output by a sweep, every neighbor is frozen at its
initial answer. Unrelated gates may have changed and may still vary.
Every active section on the chosen group is its unmodified rule.
-/

open Finset UniformBarrier
namespace Direct.Section.Edge
open Repetition.Cut Repetition.Prune Splice Skip

variable {I J : Type} {B : J → Finset I} {G : J → Event I} {H : Event J} {f : Event I}
    {j : J} {v : I} {x : Input I} {z : Tape I} {order : List I}

/-- Hypotheses on the hidden representation. The learner uses none of
these data when choosing an overwrite or a pin. -/
structure Realizes [DecidableEq I] (B : J → Finset I) (G : J → Event I) (H : Event J) (f : Event I) :
    Prop where
  uses : Uses B G
  force : Forces B G
  increasing : ∀ k, Monotone (G k)
  outer : Monotone H
  comp : ∀ w, f w = H (fun k => G k w)
  relevant : ∀ k, ∀ i ∈ B k, Essential (G k) i

variable [DecidableEq J]

theorem logical_id (up : Monotone H) {a b : Bool} {w : Input J}
    (diff : H (Splice.pin j a w) ≠ H (Splice.pin j b w)) :
    ∀ u, H (Splice.pin j u w) = u := by
  refine monotone_choice (h := fun u => H (Splice.pin j u w)) ?_ diff
  intro c d le
  apply up
  intro k
  by_cases eq : k = j
  · simpa [Splice.pin, eq] using le
  simp [Splice.pin, eq]

variable [DecidableEq I]

/-- Every possible collection of final flags preserves the last edge. -/
theorem trial_edge (start : edge f v x = true) (z : Tape I) (order : List I) :
    edge (rest f (trial f v z x order)) v (sweep f v z x order) = true := by
  let w := sweep f v z x order
  have stays (b : Bool) :
      write (pins v z w) (Splice.pin v b w) = Splice.pin v b w := by
    funext i
    by_cases e : i = v
    · simp [pins, write, e]
    cases a : z (i, 2) <;> simp [pins, write, Splice.pin, e, a]
  change edge (rest f (pins v z w)) v w = true
  simp only [edge, rest, stays]
  exact sweep_edge start z order

/-- The returned face has a full module, including relevance of every
member in the restricted target. Its active sections are exactly g. -/
structure Exposes (f g : Event I) (D : Finset I) (F : Face I) : Prop where
  free : ∀ i ∈ D, F i = none
  active : ∃ y, Active (rest f F) D y
  rule : ∀ y, Active (rest f F) D y → ∀ u, rest f F (splice D u y) = g u
  switch : Switch (rest f F) D
  relevant : ∀ i ∈ D, Essential (rest f F) i

variable [Fintype J]

theorem Follows.frozen (h : Follows B G j x z) (r : Realizes B G H f)
    (anchor : Depth.exclusive B j v) (start : edge f v x = true)
    (all : ∀ i, i ∈ order) (k : J) (near : k ∈ neighbors B j) (u : Input I) :
    rest (G k) (trial f v z x order) u = G k x := by
  apply r.force k
  intro i ex
  have ne : i ≠ v := fun e => (mem_neighbors.mp near).1 (anchor.2 k (e ▸ ex.1))
  have val := h.written r.uses r.increasing r.comp anchor start near ex (all i)
  simp [write, trial, pins, ne, (h.set k near i ex).2.2, val]

theorem Realizes.active_rule (r : Realizes B G H f) {F : Face I}
    (free : ∀ i ∈ B j, F i = none)
    (frozen : ∀ k ∈ neighbors B j, ∀ u, rest (G k) F u = G k x)
    (y : Input I) (live : Active (rest f F) (B j) y) (u : Input I) :
    rest f F (splice (B j) u y) = G j u := by
  have factor (w : Input I) :
      rest f F (splice (B j) w y) = H (Splice.pin j (G j w) (gates G F y)) := by
    refine (r.comp _).trans ?_
    apply congrArg H
    funext k
    by_cases e : k = j
    · subst k
      rw [Splice.pin, if_pos rfl]
      apply r.uses
      intro i hi
      simp [write, free i hi, splice, hi]
    rw [Splice.pin, if_neg e]
    by_cases near : k ∈ neighbors B j
    · exact (frozen k near _).trans (frozen k near y).symm
    exact outside_same r.uses near e F _ _ (fun i out => by simp [splice, out])
  obtain ⟨a, b, diff⟩ := live
  rw [factor, factor] at diff
  exact (factor u).trans (logical_id r.outer diff _)

/-- The sweep exposes the entire original gate, for any completion of
the prescribed bits and in any order visiting each position. -/
theorem Follows.exposes (h : Follows B G j x z) (r : Realizes B G H f)
    (anchor : Depth.exclusive B j v) (start : edge f v x = true)
    (all : ∀ i, i ∈ order) : Exposes f (G j) (B j) (trial f v z x order) := by
  have free (i : I) (hi : i ∈ B j) : trial f v z x order i = none := by
    simp [trial, pins, h.free i hi]
  have rule := r.active_rule free (h.frozen r anchor start all)
  have live := active_of_edge anchor.1 (trial_edge start z order)
  exact ⟨free, ⟨_, live⟩, rule,
    fun y w a b u => (rule y a u).trans (rule w b u).symm,
    fun i hi => essential_of_section (rule _ live) (r.relevant j i hi)⟩

end Direct.Section.Edge
