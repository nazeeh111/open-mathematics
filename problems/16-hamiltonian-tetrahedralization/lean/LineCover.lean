import Std

namespace LineCover

variable {V : Type}

def Walk (E : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: tail => E x y ∧ Walk E (y :: tail)

def alternating : List V → List (V × V)
  | [] => []
  | [_] => []
  | x :: y :: tail => (x,y) :: alternating tail

def endpoints (m : List (V × V)) : List V :=
  m.flatMap (fun e => [e.1, e.2])

def IsMatching (E : V → V → Prop) (m : List (V × V)) : Prop :=
  (endpoints m).Nodup ∧ ∀ e ∈ m, E e.1 e.2

private theorem ends_sub : ∀ l : List V, (endpoints (alternating l)).Sublist l
  | [] => .refl _
  | [_] => List.nil_sublist _
  | a :: b :: t => (ends_sub t).cons₂ b |>.cons₂ a

private theorem tail_walk {E : V → V → Prop} {v : V} {t : List V} (h : Walk E (v::t)) :
    Walk E t := by
  cases t with
  | nil => trivial
  | cons a t => exact h.2

private theorem alternating_edges {E : V → V → Prop} :
    ∀ (l : List V), Walk E l → ∀ e ∈ alternating l, E e.1 e.2
  | [], _, _, h => by cases h
  | [_], _, _, h => by cases h
  | a :: b :: t, h, e, he => by
    change e ∈ (a,b) :: alternating t at he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact h.1
    · exact alternating_edges t (tail_walk h.2) e hmem

theorem alternating_length : ∀ l : List V, (alternating l).length = l.length / 2
  | [] => by change 0 = 0 / 2; decide
  | [_] => by change 0 = 1 / 2; decide
  | a :: b :: t => by
    simp only [alternating, List.length_cons, alternating_length t]
    omega

private theorem all_ends_sub : ∀ parts : List (List V),
    (endpoints (parts.flatMap alternating)).Sublist parts.flatten
  | [] => .refl _
  | l :: rest => by
    simpa [endpoints] using (ends_sub l).append (all_ends_sub rest)

/-- The union of the alternating edges of vertex-disjoint path orders is a
    matching. A cycle component may be opened at any vertex for this purpose. -/
theorem component_matching {E : V → V → Prop} (parts : List (List V))
    (distinct : parts.flatten.Nodup) (walks : ∀ l ∈ parts, Walk E l) :
    IsMatching E (parts.flatMap alternating) := by
  refine ⟨List.Nodup.sublist (all_ends_sub parts) distinct, ?_⟩
  intro e he
  obtain ⟨l,hp,hmem⟩ := List.mem_flatMap.mp he
  exact alternating_edges l (walks l hp) e hmem

private theorem sum_count {c : Nat} (parts : List (List V))
    (localBound : ∀ l ∈ parts, l.length ≤ c*(alternating l).length) :
    parts.flatten.length ≤ c*(parts.flatMap alternating).length := by
  induction parts with
  | nil => simp
  | cons l t ih =>
    have hl := localBound l (by simp)
    have ht := ih (fun v h => localBound v (by simp [h]))
    simpa [Nat.mul_add] using Nat.add_le_add hl ht

/-- A disjoint union of ordered nontrivial paths/cycles with matching number
    at most r has at most 3r vertices. -/
theorem component_vertex_bound {E : V → V → Prop} {r : Nat} (parts : List (List V))
    (distinct : parts.flatten.Nodup) (walks : ∀ l ∈ parts, Walk E l)
    (nontrivial : ∀ l ∈ parts, 2 ≤ l.length)
    (bounded : ∀ m, IsMatching E m → m.length ≤ r) :
    parts.flatten.length ≤ 3*r := by
  have charge := sum_count (c:=3) parts (fun l h => by
    have := nontrivial l h
    rw [alternating_length]
    omega)
  have cap := bounded _ (component_matching parts distinct walks)
  omega

/-- With components of size exactly two the corresponding constant is 2. -/
theorem pair_vertex_bound {E : V → V → Prop} {r : Nat} (parts : List (List V))
    (distinct : parts.flatten.Nodup) (walks : ∀ l ∈ parts, Walk E l)
    (pairs : ∀ l ∈ parts, l.length = 2)
    (bounded : ∀ m, IsMatching E m → m.length ≤ r) :
    parts.flatten.length ≤ 2*r := by
  have charge := sum_count (c:=2) parts (fun l h => by
    rw [alternating_length, pairs l h]
    decide)
  have cap := bounded _ (component_matching parts distinct walks)
  omega

/-- Geometry supplies the ordered far-far components and the helper bound.
    This theorem combines them for the three possible near-anchor counts. -/
theorem one_line_bound {E : V → V → Prop} (parts : List (List V))
    (distinct : parts.flatten.Nodup) (walks : ∀ l ∈ parts, Walk E l)
    (nontrivial : ∀ l ∈ parts, 2 ≤ l.length)
    (bounded : ∀ m, IsMatching E m → m.length ≤ 4)
    (s farNear : Nat) (nearBound : s ≤ 2)
    (one : s = 1 → ∀ l ∈ parts, l.length = 2)
    (two : s = 2 → parts = [])
    (helpers : farNear ≤ 3*s*(3-s)) :
    parts.flatten.length + farNear + s ≤ 15 := by
  have cases_s : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases cases_s with rfl | rfl | rfl
  · have := component_vertex_bound parts distinct walks nontrivial bounded
    simp at helpers
    omega
  · have := pair_vertex_bound parts distinct walks (one rfl) bounded
    omega
  · simp [two rfl]
    omega

end LineCover

#print axioms LineCover.component_matching
#print axioms LineCover.component_vertex_bound
#print axioms LineCover.pair_vertex_bound
#print axioms LineCover.one_line_bound
