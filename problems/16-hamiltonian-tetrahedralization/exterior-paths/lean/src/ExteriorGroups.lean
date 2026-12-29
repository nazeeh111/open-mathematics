import ContactBound

/-!
# Uncontracted exterior groups

A group can have many vertices and arbitrary internal edges. Project each
of its vertices to its group's label. No edge joins distinct exterior
groups. Free Hamiltonian path ends may occur inside a group. In fact the
projection may repeat a label arbitrarily often. Keeping its last
occurrence and allowing every core-to-core edge preserves a walk, all
core vertices, and one occurrence of every group.
-/

namespace ExteriorPath

variable {α β : Type}

def grouped (links : α → β → Bool) : Node α β → Node α β → Prop
  | .ext a, .ext b => a = b
  | .core a, .ext b => links a b = true
  | .ext b, .core a => links a b = true
  | .core _, .core _ => True

def cores : List (Node α β) → List α
  | [] => []
  | .core t :: xs => t :: cores xs
  | .ext _ :: xs => cores xs

def labels : List (Node α β) → List β
  | [] => []
  | .core _ :: xs => labels xs
  | .ext m :: xs => m :: labels xs

theorem shuffled (xs : List (Node α β)) : xs.Perm (allNodes (cores xs) (labels xs)) := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons a xs ih =>
    cases a with
    | core t => exact List.Perm.cons _ ih
    | ext m => exact List.perm_cons_append_cons (.ext m) ih

theorem simple {xs : List (Node α β)} (a : (cores xs).Nodup) (b : (labels xs).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    cases x with
    | core t =>
      obtain ⟨no,yes⟩ := List.nodup_cons.mp a
      refine List.nodup_cons.mpr ⟨?_,ih yes b⟩
      intro mem
      rcases List.mem_append.mp ((shuffled xs).mem_iff.mp mem) with left|right
      · obtain ⟨u,hu,eq⟩ := List.mem_map.mp left
        cases eq
        exact no hu
      obtain ⟨_,_,bad⟩ := List.mem_map.mp right
      cases bad
    | ext m =>
      obtain ⟨no,yes⟩ := List.nodup_cons.mp b
      refine List.nodup_cons.mpr ⟨?_,ih a yes⟩
      intro mem
      rcases List.mem_append.mp ((shuffled xs).mem_iff.mp mem) with left|right
      · obtain ⟨_,_,bad⟩ := List.mem_map.mp left
        cases bad
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp right
      cases eq
      exact no hu

variable [DecidableEq β]

def trim : List (Node α β) → List (Node α β)
  | [] => []
  | .core t :: xs => .core t :: trim xs
  | .ext m :: xs => if m ∈ labels xs then trim xs else .ext m :: trim xs

theorem core_trim (xs : List (Node α β)) : cores (trim xs) = cores xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | core t => rw [trim,cores,cores,ih]
    | ext m =>
      rw [trim,cores]
      split
      · exact ih
      · exact ih

theorem labels_trim (xs : List (Node α β)) (m : β) :
    m ∈ labels (trim xs) ↔ m ∈ labels xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    cases x with
    | core _ => exact ih
    | ext b =>
      rw [trim,labels,List.mem_cons]
      split
      next twice =>
        rw [ih]
        exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ twice) id⟩
      next =>
        rw [labels,List.mem_cons,ih]

theorem unique_trim (xs : List (Node α β)) : (labels (trim xs)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    cases x with
    | core _ => exact ih
    | ext b =>
      rw [trim]
      split
      · exact ih
      next once =>
        exact List.nodup_cons.mpr ⟨fun h => once ((labels_trim _ _).mp h),ih⟩

private theorem count_one {l : List β} (nd : l.Nodup) (m : β) (mem : m ∈ l) :
    l.count m = 1 := by
  induction l with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : x = m
    · subst x
      rw [List.count_cons_self,List.count_eq_zero_of_not_mem no]
    rw [List.count_cons_of_ne eq]
    exact ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

theorem perm_labels (xs : List (Node α β)) {E : List β}
    (nd : E.Nodup) (all : ∀ m, m ∈ labels xs ↔ m ∈ E) :
    (labels (trim xs)).Perm E := by
  apply List.perm_iff_count.mpr
  intro m
  have iff := (labels_trim xs m).trans (all m)
  by_cases mem : m ∈ E
  · rw [count_one (unique_trim xs) m (iff.mpr mem),count_one nd m mem]
  rw [List.count_eq_zero_of_not_mem mem,
    List.count_eq_zero_of_not_mem (fun hit => mem (iff.mp hit))]

private def first (links : α → β → Bool) (t : α) : List (Node α β) → Prop
  | [] => True
  | .core _ :: _ => True
  | .ext m :: _ => links t m = true

private theorem first_trim {links : α → β → Bool} {t : α} {xs : List (Node α β)}
    (h : first links t xs) (ok : Walk (grouped links) xs) : first links t (trim xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | core _ => trivial
    | ext m =>
      rw [trim]
      split
      · have move : first links t xs ∧ Walk (grouped links) xs := by
          cases xs with
          | nil => exact ⟨trivial,trivial⟩
          | cons y ys =>
            refine ⟨?_,ok.2⟩
            cases y with
            | core _ => trivial
            | ext n =>
              have e : m = n := ok.1
              subst n
              exact h
        exact ih move.1 move.2
      · exact h

omit [DecidableEq β] in
private theorem from_core {links : α → β → Bool} {t : α} {xs : List (Node α β)}
    (h : first links t xs) (ok : Walk (allowed links) xs) :
    Walk (allowed links) (.core t :: xs) := by
  cases xs with
  | nil => trivial
  | cons y ys => cases y <;> exact ⟨h,ok⟩

theorem walk_trim {links : α → β → Bool} {xs : List (Node α β)}
    (ok : Walk (grouped links) xs) : Walk (allowed links) (trim xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have rest : Walk (grouped links) xs := by
      cases xs with
      | nil => trivial
      | cons _ _ => exact ok.2
    cases x with
    | core t =>
      have lead : first links t xs := by
        cases xs with
        | nil => trivial
        | cons y ys => cases y <;> exact ok.1
      exact from_core (first_trim lead rest) (ih rest)
    | ext m =>
      rw [trim]
      split
      · exact ih rest
      next once =>
        cases xs with
        | nil => trivial
        | cons y ys =>
          cases y with
          | core t => exact ⟨ok.1,ih rest⟩
          | ext n =>
            have e : m = n := ok.1
            exact (once (List.mem_cons.mpr (Or.inl e))).elim

/-- Any projected walk that covers the core once and visits all exterior
groups gives a Hamiltonian path of the core clique with one vertex per group. -/
theorem compress {links : α → β → Bool} {xs : List (Node α β)}
    {E : List β} (nd : E.Nodup) (coreOnce : (cores xs).Nodup)
    (seen : ∀ m, m ∈ labels xs ↔ m ∈ E)
    (walk : Walk (grouped links) xs) :
    Hamilton (allowed links) (allNodes (cores xs) E) := by
  have p := shuffled (trim xs)
  rw [core_trim] at p
  refine ⟨trim xs,p.trans ?_,simple (by rw [core_trim]; exact coreOnce) (unique_trim _),walk_trim walk⟩
  exact List.Perm.append (List.Perm.refl _) ((perm_labels xs nd seen).map Node.ext)

#print axioms walk_trim
#print axioms compress

end ExteriorPath
