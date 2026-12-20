import MorganChart

/-! Morgan, Chapter 4, pp. 33–35. Each state indexes one port at
a candidate vertex. An incoming edge leaves exactly the listed
other ports at the next vertex. Their local validity is checked
even at branching vertices. -/
namespace Morgan

structure EdgeChoice (n : Nat) where
  leafOK : Bool
  edgeOK : Bool
  rest : List (Fin n)
deriving Repr

variable {n : Nat}

def alternatives (e : EdgeChoice n) : List (Rule n) :=
  [⟨e.leafOK, []⟩, ⟨e.edgeOK && !e.rest.isEmpty, e.rest⟩]

abbrev Ports (n : Nat) := Fin n → List (EdgeChoice n)

def compile (p : Ports n) : Chart n := fun i => (p i).flatMap alternatives

inductive Branch (p : Ports n) : Fin n → Prop where
  | tip {i e} : e ∈ p i → e.leafOK = true → Branch p i
  | fork {i e} : e ∈ p i → e.edgeOK = true → e.rest ≠ [] →
      (∀ j ∈ e.rest, Branch p j) → Branch p i

theorem branch_iff (p : Ports n) (i : Fin n) :
    (run (compile p) n).get i = true ↔ Branch p i := by
  rw [exact_chart]
  constructor
  · intro h
    induction h with
    | @node i r mem ok _ ih =>
      obtain ⟨e,he,alt⟩ := List.mem_flatMap.mp mem
      simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at alt
      rcases alt with rfl|rfl
      · exact .tip he ok
      · simp at ok
        exact .fork he ok.1 ok.2 ih
  · intro h
    induction h with
    | @tip i e he ok =>
      exact .node (r := ⟨e.leafOK,[]⟩)
        (List.mem_flatMap.mpr ⟨e,he,by simp [alternatives]⟩) ok (by simp)
    | @fork i e he ok ne _ ih =>
      exact .node (r := ⟨e.edgeOK && !e.rest.isEmpty,e.rest⟩)
        (List.mem_flatMap.mpr ⟨e,he,by simp [alternatives]⟩) (by simp [ne,ok]) ih

def solve (p : Ports n) (roots : List (Rule n)) := accepts (compile p) roots

theorem solve_iff (p : Ports n) (roots : List (Rule n)) :
    solve p roots = true ↔
    ∃ r ∈ roots, r.enabled = true ∧ ∀ i ∈ r.children, Branch p i := by
  simp only [solve,accepts,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,branch_iff]

private def test (ok : Bool) : Ports 3 := fun i =>
  if i.val = 0 then [⟨false,ok,[1,2]⟩] else [⟨true,false,[]⟩]

example : solve (test true) [⟨true,[0]⟩] = true := by decide
example : solve (test false) [⟨true,[0]⟩] = false := by decide
example : solve (n := 1) (fun _ => [⟨false,true,[0]⟩]) [⟨true,[0]⟩] = false := by decide
example : solve (n := 0) (fun _ => []) [⟨true,[]⟩] = true := by decide
example : solve (n := 0) (fun _ => []) [] = false := by decide

#print axioms solve_iff
end Morgan
