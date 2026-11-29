import Lean

namespace ExtremalPersistence.PrefixBound

abbrev Component := Nat × Nat

def leftSize (components : List Component) : Nat :=
  (components.map Prod.fst).sum

def rightSize (components : List Component) : Nat :=
  (components.map Prod.snd).sum

def capacity (components : List Component) : Nat :=
  (components.map fun (a, b) => a * b).sum

def rank (components : List Component) : Nat :=
  (components.map fun (a, b) => a + b - 1).sum

def nontrivial (components : List Component) : Prop :=
  ∀ c ∈ components, 0 < c.1 ∧ 0 < c.2

-- Consolidate two bipartite components by identifying one vertex on the left.
theorem consolidation (head : Component) (rest : List Component)
    (positive : nontrivial (head :: rest)) :
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧
      a ≤ leftSize (head :: rest) ∧ b = rightSize (head :: rest) ∧
      a + b - 1 = rank (head :: rest) ∧ capacity (head :: rest) ≤ a * b := by
  induction rest generalizing head with
  | nil =>
    obtain ⟨ha, hb⟩ := positive head (by simp)
    exact ⟨head.1, head.2, ha, hb, by simp [leftSize], by simp [rightSize],
      by cases head <;> simp [rank], by cases head <;> simp [capacity]⟩
  | cons next tail ih =>
    obtain ⟨ha, hb⟩ := positive head (by simp)
    have hp : nontrivial (next :: tail) := by
      intro c hc
      exact positive c (List.mem_cons_of_mem _ hc)
    obtain ⟨a, b, ha', hb', hl, hr, hRank, hCap⟩ := ih next hp
    refine ⟨head.1 + a - 1, head.2 + b, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [leftSize, List.map_cons, List.sum_cons] at hl ⊢
      omega
    · simp only [rightSize, List.map_cons, List.sum_cons] at hr ⊢
      omega
    · cases head
      simp only [rank, List.map_cons, List.sum_cons] at hRank ⊢
      omega
    · obtain ⟨x, y⟩ := head
      change 0 < x at ha
      have ha₀ : x = (x - 1) + 1 := by omega
      have ha₀' : a = (a - 1) + 1 := by omega
      calc
        capacity ((x, y) :: next :: tail)
            = x * y + capacity (next :: tail) := rfl
        _ ≤ x * y + a * b := Nat.add_le_add_left hCap _
        _ ≤ (x + a - 1) * (y + b) := by
          rw [show x + a - 1 = (x - 1) + (a - 1) + 1 by omega]
          rw [congrArg (· * y) ha₀, congrArg (· * b) ha₀']
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          omega

end ExtremalPersistence.PrefixBound
