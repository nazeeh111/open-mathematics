import Std

namespace CollapsibleFill

abbrev Edge (V : Type) := V × V

/-- Edges have distinct positions in a list; parallel edges are permitted. -/
def degree [DecidableEq V] (edges : List (Edge V)) (v : V) : Nat :=
  match edges with
  | [] => 0
  | (x,y) :: rest =>
    (if x = v then 1 else 0) + (if y = v then 1 else 0) + degree rest v

/-- Every vertex pair can be joined by undirected edges of the selection. -/
inductive Joined (edges : List (Edge V)) : V → V → Prop where
  | refl (v) : Joined edges v v
  | edge {x y} : (x,y) ∈ edges → Joined edges x y
  | symm {x y} : Joined edges x y → Joined edges y x
  | trans {x y z} : Joined edges x y → Joined edges y z → Joined edges x z

def Connected (edges : List (Edge V)) : Prop :=
  ∀ x y, Joined edges x y

def occurrences [DecidableEq V] (v : V) : List V → Nat
  | [] => 0
  | u :: rest => (if u = v then 1 else 0) + occurrences v rest

/-- A demand of even length requests odd degree at labels occurring an odd
number of times. Any even-cardinality subset is represented by listing it. -/
def Collapsible [DecidableEq V] (graph : List (Edge V)) : Prop :=
  ∀ demand : List V, demand.length % 2 = 0 →
    ∃ selected : List (Edge V), selected.Sublist graph ∧ Connected selected ∧
      ∀ v, degree selected v % 2 = occurrences v demand % 2

private def liftEdge (e : Edge V) : Edge (Option V) := (some e.1, some e.2)

private theorem lift_degree [DecidableEq V] (f : List (Edge V)) (v : V) :
    degree (f.map liftEdge) (some v) = degree f v ∧
      degree (f.map liftEdge) (none : Option V) = 0 := by
  induction f with
  | nil => simp [degree]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    simp [degree, liftEdge, ih.1, ih.2]

private theorem map_walk {edges : List (Edge V)} {larger : List (Edge (Option V))}
    (contains : ∀ e ∈ edges, liftEdge e ∈ larger) {x y : V}
    (h : Joined edges x y) : Joined larger (some x) (some y) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (contains _ h)
  | symm _ ih => exact .symm ih
  | trans _ _ first second => exact .trans first second

private theorem lift_connected (p : V) {edges : List (Edge V)}
    {larger : List (Edge (Option V))} (old : Connected edges)
    (contains : ∀ e ∈ edges, liftEdge e ∈ larger)
    (spoke : (none,some p) ∈ larger) : Connected larger := by
  have root : ∀ z, Joined larger (none : Option V) z := by
    intro z
    cases z with
    | none => exact .refl _
    | some v => exact .trans (.edge spoke) (map_walk contains (old p v))
  exact fun x y => .trans (.symm (root x)) (root y)

private theorem project_count [DecidableEq V] (d : List (Option V)) (p v : V) :
    occurrences v (d.map (fun x => x.getD p)) =
      occurrences (some v) d + (if p = v then occurrences none d else 0) := by
  induction d with
  | nil => simp [occurrences]
  | cons x xs ih =>
    cases x with
    | none =>
      by_cases h : p = v <;> simp [occurrences, h] at ih ⊢ <;> omega
    | some u =>
      by_cases h : p = v <;> by_cases j : u = v <;>
        simp [occurrences, h, j] at ih ⊢ <;> omega

/-- Add a new vertex with edges to two old vertices. If the endpoints coincide,
the two positions represent parallel edges. -/
def adjoin (g : List (Edge V)) (p q : V) : List (Edge (Option V)) :=
  (none,some p) :: (none,some q) :: g.map liftEdge

theorem two_links [DecidableEq V] {g : List (Edge V)} (old : Collapsible g)
    (p q : V) : Collapsible (adjoin g p q) := by
  intro d even
  let base := d.map (fun x => x.getD p)
  have len : base.length % 2 = 0 := by simpa [base] using even
  have count : ∀ v, occurrences v base =
      occurrences (some v) d + (if p = v then occurrences none d else 0) :=
    fun v => project_count d p v
  by_cases odd : occurrences none d % 2 = 1
  · obtain ⟨s, sub, con, par⟩ := old base len
    let out := (none,some p) :: s.map liftEdge
    refine ⟨out, ?_, ?_, ?_⟩
    · exact (sub.map liftEdge |>.cons (none,some q)).cons₂ _
    · apply lift_connected p con
      · intro e he
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,he,rfl⟩)
      · exact .head _
    · intro v
      cases v with
      | none => simpa [out, degree, (lift_degree s p).2] using odd.symm
      | some v =>
        have hyp := par v
        rw [count] at hyp
        by_cases h : p = v <;> simp [out, degree, (lift_degree s v).1, h] at * <;> omega
  · obtain ⟨s, sub, con, par⟩ := old (p::q::base) (by simp; omega)
    let out := adjoin s p q
    refine ⟨out, (sub.map liftEdge |>.cons₂ _).cons₂ _, ?_, ?_⟩
    · apply lift_connected p con
      · intro e he
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,he,rfl⟩))
      · exact .head _
    · intro v
      cases v with
      | none =>
        simp [out, adjoin, degree, (lift_degree s p).2]
        omega
      | some v =>
        have hyp := par v
        simp only [occurrences, count] at hyp
        by_cases h : p = v <;> by_cases j : q = v <;>
          simp [out, adjoin, degree, (lift_degree s v).1, h, j] at * <;> omega

def triangle : List (Edge (Fin 3)) := [(0,1), (1,2), (2,0)]

private theorem counts_three (d : List (Fin 3)) :
    occurrences 0 d + occurrences 1 d + occurrences 2 d = d.length := by
  induction d with
  | nil => rfl
  | cons v d ih =>
    have options : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases options with rfl | rfl | rfl <;> simp [occurrences] <;> omega

private def adjacent {V} (s : List (Edge V)) (x y : V) : Prop :=
  (x,y) ∈ s ∨ (y,x) ∈ s

private instance [DecidableEq V] (s : List (Edge V)) (x y : V) :
    Decidable (adjacent s x y) := by unfold adjacent; infer_instance

private theorem adjacent_walk {s : List (Edge V)} {x y : V} :
    adjacent s x y → Joined s x y
  | .inl h => .edge h
  | .inr h => .symm (.edge h)

private theorem connected_star (s : List (Edge (Fin 3))) (h : Fin 3)
    (center : ∀ x, x = h ∨ adjacent s x h) : Connected s := by
  have reach : ∀ x, Joined s x h := by
    intro x
    rcases center x with rfl | edge
    · exact .refl _
    · exact adjacent_walk edge
  exact fun x y => .trans (reach x) (.symm (reach y))

/-- Choose a cycle for zero odd vertices, or a two-edge path for two odd vertices. -/
theorem triangle_collapsible : Collapsible triangle := by
  intro d even
  have total := counts_three d
  let x := occurrences 0 d
  let y := occurrences 1 d
  let z := occurrences 2 d
  have sum : x+y+z = d.length := total
  have hv : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by intro v; omega
  by_cases a : x % 2 = 0 <;> by_cases b : y % 2 = 0
  · refine ⟨triangle, .refl _, connected_star _ 0 (by intro t; rcases hv t with rfl | rfl | rfl <;> decide), ?_⟩
    intro v
    rcases hv v with rfl | rfl | rfl <;> change 0 = _ <;>
      first | exact a.symm | exact b.symm | change 0 = z % 2; omega
  · refine ⟨[(0,1), (2,0)], by decide, connected_star _ 0 (by intro t; rcases hv t with rfl | rfl | rfl <;> decide), ?_⟩
    intro v
    rcases hv v with rfl | rfl | rfl
    · exact a.symm
    · change 1 = y % 2; omega
    · change 1 = z % 2; omega
  · refine ⟨[(0,1), (1,2)], by decide, connected_star _ 1 (by intro t; rcases hv t with rfl | rfl | rfl <;> decide), ?_⟩
    intro v
    rcases hv v with rfl | rfl | rfl
    · change 1 = x % 2; omega
    · exact b.symm
    · change 1 = z % 2; omega
  · refine ⟨[(1,2), (2,0)], by decide, connected_star _ 2 (by intro t; rcases hv t with rfl | rfl | rfl <;> decide), ?_⟩
    intro v
    rcases hv v with rfl | rfl | rfl
    · change 1 = x % 2; omega
    · change 1 = y % 2; omega
    · change 0 = z % 2; omega

/-- Build the cone over a tree with at least one edge, in parent-before-child
order. The first two tree vertices form the base triangle with the root. -/
inductive TreeFan : (V : Type) → List (Edge V) → V → Prop where
  | base : TreeFan (Fin 3) triangle 0
  | attach {g : List (Edge V)} {root : V} (earlier : TreeFan V g root)
      (parent : V) (treeVertex : parent ≠ root) :
      TreeFan (Option V) (adjoin g root parent) (some root)

private theorem transport_decision {V : Type} {g : List (Edge V)}
    {a b : DecidableEq V} (h : @Collapsible V a g) : @Collapsible V b g := by
  have same : a = b := funext fun x => funext fun y => Subsingleton.elim _ _
  cases same
  exact h

theorem tree_fan_collapsible {g : List (Edge V)} {root : V}
    (fan : TreeFan V g root) : ∀ [DecidableEq V], Collapsible g := by
  induction fan with
  | base => intro inst; exact transport_decision triangle_collapsible
  | @attach W g root _ p _ ih =>
    intro inst
    classical
    exact transport_decision (two_links (ih) root p)

#print axioms tree_fan_collapsible
#print axioms triangle_collapsible
#print axioms two_links

end CollapsibleFill
