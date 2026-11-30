import Std

namespace TrailEnds

universe v

variable {V : Type v}

/-- The successive ordered pairs in a walk written as a list of vertices. -/
def steps : List V → List (V × V)
  | a :: b :: rest => (a, b) :: steps (b :: rest)
  | _ => []

/-- Equality of edges with orientation ignored. -/
def sameEdge (e f : V × V) : Prop :=
  e = f ∨ (e.1 = f.2 ∧ e.2 = f.1)

/-- A contiguous segment of a list. -/
def Factor (small large : List V) : Prop :=
  ∃ before after, large = before ++ small ++ after

private theorem Factor.trans {u v w : List V} (h₁ : Factor u v) (h₂ : Factor v w) :
    Factor u w := by
  obtain ⟨a, b, rfl⟩ := h₁
  obtain ⟨c, d, rfl⟩ := h₂
  exact ⟨c ++ a, b ++ d, by simp [List.append_assoc]⟩

private theorem steps_append_left (u v : List V) :
    (steps u).Sublist (steps (u ++ v)) := by
  induction u with
  | nil => simp [steps]
  | cons a rest ih =>
    cases rest with
    | nil => simp [steps]
    | cons b tail =>
      exact List.Sublist.cons₂ (a, b) ih

private theorem steps_append_right (u v : List V) :
    (steps v).Sublist (steps (u ++ v)) := by
  induction u with
  | nil => exact List.Sublist.refl _
  | cons a rest ih =>
    change (steps v).Sublist (steps (a :: (rest ++ v)))
    generalize rest ++ v = tail at ih ⊢
    cases tail with
    | nil => exact ih
    | cons b tail => exact List.Sublist.cons (a, b) ih

theorem factor_steps {u v : List V} (h : Factor u v) :
    (steps u).Sublist (steps v) := by
  obtain ⟨before, after, rfl⟩ := h
  rw [List.append_assoc]
  exact (steps_append_left u after).trans (steps_append_right before (u ++ after))

private def Spans (required : V → Prop) (w : List V) : Prop :=
  ∀ x, required x → x ∈ w

private theorem minimal_factor (required : V → Prop) (w : List V)
    (h : Spans required w) :
    ∃ u, Factor u w ∧ Spans required u ∧
      ∀ v, Factor v u → Spans required v → u.length ≤ v.length := by
  classical
  by_cases minimal : ∀ v, Factor v w → Spans required v → w.length ≤ v.length
  · exact ⟨w, ⟨[], [], by simp⟩, h, minimal⟩
  · simp only [Classical.not_forall, Classical.not_imp, Nat.not_le] at minimal
    obtain ⟨v, factor, spans, shorter⟩ := minimal
    obtain ⟨u, inner, covers, minimal⟩ := minimal_factor required v spans
    exact ⟨u, inner.trans factor, covers, minimal⟩
termination_by w.length

/-- A spanning undirected trail on at least two required vertices has a contiguous
spanning trail whose two endpoints are distinct and each occurs exactly once. -/
theorem spanning_trail_with_unique_ends
    (adj : V → V → Prop) (required : V → Prop) (w : List V)
    (walk : ∀ e ∈ steps w, adj e.1 e.2)
    (simple : (steps w).Pairwise (fun e f => ¬ sameEdge e f))
    (spans : ∀ x, required x → x ∈ w)
    {x y : V} (hx : required x) (hy : required y) (distinct : x ≠ y) :
    ∃ u a middle b, Factor u w ∧ u = a :: (middle ++ [b]) ∧
      a ∉ middle ++ [b] ∧ b ∉ a :: middle ∧ a ≠ b ∧
      (∀ z, required z → z ∈ u) ∧
      (∀ e ∈ steps u, adj e.1 e.2) ∧
      (steps u).Pairwise (fun e f => ¬ sameEdge e f) := by
  obtain ⟨u, factor, covers, minimal⟩ := minimal_factor required w spans
  have ux := covers x hx
  have uy := covers y hy
  cases u with
  | nil => simp at ux
  | cons a rest =>
    obtain empty | ⟨middle, b, shape⟩ := List.eq_nil_or_concat rest
    · subst rest
      have ex : x = a := by simpa using ux
      have ey : y = a := by simpa using uy
      exact (distinct (ex.trans ey.symm)).elim
    · rw [List.concat_eq_append] at shape
      subst rest
      have uniqueFirst : a ∉ middle ++ [b] := by
        intro repeatFirst
        have smaller := minimal (middle ++ [b]) ⟨[a], [], by simp⟩ (by
          intro z hz
          rcases List.mem_cons.mp (covers z hz) with rfl | mem
          · exact repeatFirst
          · exact mem)
        simp at smaller
        omega
      have uniqueLast : b ∉ a :: middle := by
        intro repeatLast
        have smaller := minimal (a :: middle) ⟨[], [b], by simp⟩ (by
          intro z hz
          have mem : z ∈ (a :: middle) ++ [b] := covers z hz
          rcases List.mem_append.mp mem with mem | last
          · exact mem
          · have eq : z = b := by simpa using last
            simpa [eq] using repeatLast)
        simp at smaller
        omega
      have different : a ≠ b := by
        intro eq
        apply uniqueFirst
        simp [eq]
      have sub := factor_steps factor
      exact ⟨_, a, middle, b, factor, rfl, uniqueFirst, uniqueLast, different,
        covers, fun e mem => walk e (sub.subset mem), List.Pairwise.sublist sub simple⟩

#print axioms spanning_trail_with_unique_ends

end TrailEnds
