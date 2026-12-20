import MorganRegions

/-! Check usage of a list of physical events throughout a derivation.
Budgets describe subregions. They are checked, never assumed. -/
namespace Morgan
namespace Usage
variable {n : Nat}

abbrev Budget (n : Nat) := Fin n → List Nat

def footprint (b : Budget n) (c : Candidate n) :=
  c.localPart.events ++ c.children.flatMap b

def valid (b : Budget n) (target : List Nat) (c : Candidate n) : Bool :=
  decide (List.Perm (footprint b c) target)

def restrict (b : Budget n) (z : Input n) : Input n :=
  fun i => (z i).filter (valid b (b i))

inductive Covers (b : Budget n) (z : Input n) : Fin n → List Nat → Prop where
  | node {i c s} : c ∈ z i → c.localPart.good →
      (footprint b c).Perm s →
      (∀ j ∈ c.children, Covers b z j (b j)) → Covers b z i s

theorem coverage (b : Budget n) (z : Input n) (i : Fin n) :
    Realizes (restrict b z) i ↔ Covers b z i (b i) := by
  constructor
  · intro h
    induction h with
    | vertex m on _ ih =>
      have f := List.mem_filter.mp m
      exact .node f.1 on (of_decide_eq_true f.2) ih
  · intro h
    generalize eq : b i = s at h
    induction h with
    | @node i c s m on perm _ ih =>
      subst s
      exact .vertex (List.mem_filter.mpr ⟨m,decide_eq_true perm⟩) on (fun j hj => ih j hj rfl)

def solve (b : Budget n) (z : Input n) (roots : List (Candidate n)) (target : List Nat) :=
  decideRegions (restrict b z) (roots.filter (valid b target))

theorem solve_iff (b : Budget n) (z : Input n) (roots : List (Candidate n)) (target : List Nat) :
    solve b z roots target = true ↔ ∃ c ∈ roots, c.localPart.good ∧
    (footprint b c).Perm target ∧ ∀ j ∈ c.children, Covers b z j (b j) := by
  rw [solve,complete_regions]
  simp only [List.mem_filter,valid,decide_eq_true_eq,coverage]
  constructor
  · rintro ⟨c,⟨m,p⟩,a,h⟩
    exact ⟨c,m,a,p,h⟩
  · rintro ⟨c,m,a,p,h⟩
    exact ⟨c,⟨m,p⟩,a,h⟩

theorem unique (b : Budget n) (z : Input n) (roots : List (Candidate n))
    (target : List Nat) (nd : target.Nodup)
    (h : solve b z roots target = true) :
    ∃ c ∈ roots, (footprint b c).Nodup ∧ ∀ j ∈ c.children, Covers b z j (b j) := by
  obtain ⟨c,m,_,p,f⟩ := (solve_iff _ _ _ _).mp h
  exact ⟨c,m,p.nodup_iff.mpr nd,f⟩

private theorem child_le (b : Budget n) (is : List (Fin n)) (j : Fin n) (h : j ∈ is) :
    (b j).length ≤ (is.flatMap b).length := by
  induction is with
  | nil => simp at h
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with e|m
    · subst j
      omega
    · have := ih m
      omega

theorem decrease {b : Budget n} {c : Candidate n} {s : List Nat}
    (p : (footprint b c).Perm s) (nonempty : c.localPart.events ≠ [])
    (j : Fin n) (m : j ∈ c.children) : (b j).length < s.length := by
  have le := child_le b _ j m
  rw [← p.length_eq,footprint,List.length_append]
  have pos : 0 < c.localPart.events.length := by
    cases e : c.localPart.events with
    | nil => exact False.elim (nonempty e)
    | cons => simp
  omega

theorem child_unique {b : Budget n} {c : Candidate n} {s : List Nat}
    (p : (footprint b c).Perm s) (nd : s.Nodup)
    (j : Fin n) (m : j ∈ c.children) : (b j).Nodup := by
  have all := p.nodup_iff.mpr nd
  have part : (b j).Sublist (c.children.flatMap b) := by
    generalize c.children = l at m ⊢
    induction l with
    | nil => simp at m
    | cons i l ih =>
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp m with e|h
      · subst j
        exact List.sublist_append_left _ _
      · exact (ih h).trans (List.sublist_append_right _ _)
  exact all.sublist (part.trans (List.sublist_append_right _ _))

private def part (i : Nat) (l : List (Fin 2)) : Candidate 2 :=
  ⟨⟨[i],[i],[]⟩,l⟩
private def events : Budget 2 := fun i => [i.val]
private def leaves : Input 2 := fun i => [part i.val []]

example : solve events leaves [part 2 [1,0]] [0,1,2] = true := by decide
example : solve events leaves [part 2 [0,0]] [0,1,2] = false := by decide
example : solve events leaves [part 2 [1]] [0,1,2] = false := by decide

#print axioms solve_iff
#print axioms unique
end Usage
end Morgan
