import EightObstruction
import ExteriorGroups

/-!
# Augmentation by whole exterior pieces

A label is one of the six pairs of hull triangles. The function tag groups
the vertices outside the core. There must be at least one vertex in each
group, edges between different groups are forbidden, and any contact with
the core must go to an owner of one of the two hull triangles of its group.
No restriction on edges within a group is needed.
-/

namespace EightPoints
open ExteriorPath

variable {β : Type}

def forget (tag : β → Mark) : Node Tet β → Node Tet Mark
  | .core t => .core t
  | .ext x => .ext (tag x)

def Respects (tag : β → Mark) (edge : Node Tet β → Node Tet β → Prop) :=
  ∀ x y, edge x y → grouped touches (forget tag x) (forget tag y)

def AllMarks (tag : β → Mark) (external : List β) :=
  ∀ m, (∃ x ∈ external, tag x = m) ↔ m ∈ marks

theorem perm_cores {α γ : Type} {xs ys : List (Node α γ)} (h : xs.Perm ys) :
    (cores xs).Perm (cores ys) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
    cases x
    · exact List.Perm.cons _ ih
    · exact ih
  | swap x y zs =>
    cases x <;> cases y <;> first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _
  | trans _ _ a b => exact a.trans b

theorem perm_exterior {α γ : Type} {xs ys : List (Node α γ)} (h : xs.Perm ys) :
    (labels xs).Perm (labels ys) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
    cases x
    · exact ih
    · exact List.Perm.cons _ ih
  | swap x y zs =>
    cases x <;> cases y <;> first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _
  | trans _ _ a b => exact a.trans b

theorem label_order (tag : β → Mark) (T : List Tet) (Y : List β) :
    cores ((allNodes T Y).map (forget tag)) = T ∧
    labels ((allNodes T Y).map (forget tag)) = Y.map tag := by
  induction T with
  | nil =>
    induction Y with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      exact ⟨ih.1,congrArg (List.cons (tag x)) ih.2⟩
  | cons t ts ih =>
    exact ⟨congrArg (List.cons t) ih.1,ih.2⟩

theorem walk_projection {tag : β → Mark} {edge : Node Tet β → Node Tet β → Prop}
    (law : Respects tag edge) {xs : List (Node Tet β)} (path : Walk edge xs) :
    Walk (grouped touches) (xs.map (forget tag)) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys => exact ⟨law _ _ path.1,ih path.2⟩

theorem Balanced.reindex {T T' : List Tet} (h : Balanced T) (perm : T'.Perm T) :
    Balanced T' := by
  refine ⟨fun t ht => h.sorted t (perm.mem_iff.mp ht),?_⟩
  intro f hf
  rw [perm_total _ perm,h.boundary f hf]

theorem unique_core {T : List Tet} {external : List β} (h : (allNodes T external).Nodup) :
    T.Nodup := by
  induction T with
  | nil => exact List.nodup_nil
  | cons t ts ih =>
    have p := List.nodup_cons.mp (show (.core t :: allNodes ts external).Nodup from h)
    exact List.nodup_cons.mpr ⟨fun ht => p.1 (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨t,ht,rfl⟩))),ih p.2⟩

/-- The exterior pieces can even be arbitrary nonempty graphs attached
through the prescribed pairs. Repeated visits to a piece and a free end
inside a piece are allowed by the projection argument. -/
theorem expand_obstruction {T : List Tet} {external : List β} {tag : β → Mark}
    {edge : Node Tet β → Node Tet β → Prop}
    (obstruction : ¬ Hamilton (allowed touches) (allNodes T marks))
    (all : AllMarks tag external) (law : Respects tag edge) :
    ¬ Hamilton edge (allNodes T external) := by
  rintro ⟨xs,perm,nd,walk⟩
  have unique := unique_core (perm.nodup_iff.mp nd)
  have p := perm.map (forget tag)
  obtain ⟨x,y⟩ := label_order tag T external
  have pc := perm_cores p
  have pe := perm_exterior p
  rw [x] at pc
  rw [y] at pe
  have seen : ∀ m, m ∈ labels (xs.map (forget tag)) ↔ m ∈ marks := by
    intro m
    rw [pe.mem_iff,List.mem_map]
    exact all m
  obtain ⟨ys,order,no,step⟩ :=
    compress marks_nodup (pc.nodup_iff.mpr unique) seen (walk_projection law walk)
  exact obstruction ⟨ys,order.trans ((pc.map Node.core).append_right _),no,step⟩

theorem no_path_expanded {T : List Tet} {external : List β} {tag : β → Mark}
    {edge : Node Tet β → Node Tet β → Prop} (balance : Balanced T)
    (all : AllMarks tag external) (law : Respects tag edge) :
    ¬ Hamilton edge (allNodes T external) :=
  expand_obstruction (no_path_clique balance) all law

/-- An ordinary triangulation has a simpler incidence description.
Each hull face occurs once in the prescribed orientation. Every other
face occurs either nowhere or twice with opposite signs. -/
def ownerSigns (T : List Tet) (f : Face) : List Int :=
  (T.filter (fun t => owns t f)).map (incidence f)

def Regular (T : List Tet) : Prop :=
  ∀ f ∈ faces, if required f = 0 then
    ownerSigns T f = [] ∨ ownerSigns T f = [1,-1] ∨ ownerSigns T f = [-1,1]
  else ownerSigns T f = [required f]

theorem sum_ownerSigns (T : List Tet) (f : Face) :
    total (incidence f) T = total id (ownerSigns T f) := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    simp only [ownerSigns] at ih ⊢
    rw [total,ih,List.filter_cons]
    cases e : opposite f t with
    | none =>
      rw [if_neg (by simp [owns,e]),show incidence f t = 0 by simp [incidence,e],Int.zero_add]
    | some a =>
      rw [if_pos (by simp [owns,e])]
      rfl

theorem Regular.balance {T : List Tet} (law : Regular T)
    (sorted : ∀ t ∈ T, Sorted t) : Balanced T := by
  refine ⟨sorted,?_⟩
  intro f hf
  have edge := law _ hf
  rw [sum_ownerSigns]
  by_cases inside : required f = 0
  · rw [if_pos inside] at edge
    rcases edge with none|a|b <;> rw [inside] <;> first | rw [none] | rw [a] | rw [b]
    all_goals rfl
  rw [if_neg inside] at edge
  rw [edge,total,total,Int.add_zero]
  rfl

theorem regular_no_path {T : List Tet} (sorted : ∀ t ∈ T, Sorted t) (law : Regular T) :
    ¬ Hamilton adjacency (allNodes T marks) :=
  no_path (law.balance sorted)

#print axioms expand_obstruction
#print axioms no_path_expanded
#print axioms Regular.balance
#print axioms regular_no_path

end EightPoints
