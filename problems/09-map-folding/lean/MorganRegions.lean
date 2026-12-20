import MorganPorts
import MorganRays

/-! Compile materialized region descriptions into the branch table.
A region lists every exposed top/bottom pair to check. -/
namespace Morgan

structure Span where
  upper : List Bool
  lower : List Bool
  left : Int
  right : Int

def Span.good (s : Span) := Rays.Gaps s.upper s.lower s.left s.right

def Span.check (s : Span) := Rays.scan s.upper s.lower s.left s.right

structure Region where
  events : List Nat
  required : List Nat
  spans : List Span

/-- The expected list is in centerline order. The enumerator must
provide the used events in this same order, retaining multiplicities. -/
def Region.good (z : Region) :=
  z.events = z.required ∧ ∀ s ∈ z.spans, s.good

def Region.check (z : Region) :=
  decide (z.events = z.required) && z.spans.all Span.check

theorem region_iff (z : Region) : z.check = true ↔ z.good := by
  simp [Region.good,Region.check,Span.good,Span.check,List.all_eq_true,Rays.greedy]

variable {n : Nat}

structure Candidate (n : Nat) where
  localPart : Region
  children : List (Fin n)

abbrev Input (n : Nat) := Fin n → List (Candidate n)

def rule (c : Candidate n) : Rule n := ⟨c.localPart.check,c.children⟩

def program (z : Input n) : Chart n := fun i => (z i).map rule

inductive Realizes (z : Input n) : Fin n → Prop where
  | vertex {i c} : c ∈ z i → c.localPart.good →
      (∀ j ∈ c.children, Realizes z j) → Realizes z i

theorem realizes_iff (z : Input n) (i : Fin n) :
    Derives (program z) i ↔ Realizes z i := by
  constructor
  · intro h
    induction h with
    | node m on _ ih =>
      obtain ⟨c,inList,rfl⟩ := List.mem_map.mp m
      exact .vertex inList ((region_iff _).mp on) ih
  · intro h
    induction h with
    | @vertex i c m on _ ih =>
      exact .node (r := rule c) (List.mem_map.mpr ⟨c,m,rfl⟩) ((region_iff _).mpr on) ih

def decideRegions (z : Input n) (roots : List (Candidate n)) :=
  accepts (program z) (roots.map rule)

theorem complete_regions (z : Input n) (roots : List (Candidate n)) :
    decideRegions z roots = true ↔
    ∃ c ∈ roots, c.localPart.good ∧ ∀ i ∈ c.children, Realizes z i := by
  rw [decideRegions,accepts_iff]
  simp only [List.mem_map,realizes_iff]
  constructor
  · rintro ⟨_,⟨c,h,rfl⟩,e,hs⟩
    exact ⟨c,h,(region_iff _).mp e,hs⟩
  · rintro ⟨c,h,e,hs⟩
    exact ⟨rule c,⟨c,h,rfl⟩,(region_iff _).mpr e,hs⟩

theorem table_bound (z : Input n) (m : Nat) (width : ∀ i, (z i).length ≤ m)
    (degree : ∀ i, ∀ c ∈ z i, c.children.length ≤ 2) :
    (counted (program z) n).2 ≤ n + n * (n * (1 + m * 3)) := by
  apply work _ m 2
  · intro i
    simpa [program] using width i
  · intro i r h
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp h
    exact degree i c mem

#print axioms complete_regions
#print axioms table_bound
end Morgan
