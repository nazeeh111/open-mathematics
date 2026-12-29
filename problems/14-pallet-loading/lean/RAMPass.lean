import RAMListReader

/-! A direct execution of the list passes. It consumes each source
cell once, stores the survivors in order, counts both lists, and
records all coordinates read along the way. Its per-cell allowance
is covered by the trace in the verifier. -/

namespace PalletLoading.Waste.RAM.Queue

open Word Lines

structure Pass where
  cells : List Cell
  before : ℕ
  after : ℕ
  stats : Trace

def visit (p : Box) : List Cell → Pass
  | [] => ⟨[],0,0,Trace.row 4 [0]⟩
  | z::zs =>
    let t := visit p zs
    let save := keep p z
    let l := if save then z::t.cells else t.cells
    let old := t.before+1
    let new := if save then t.after+1 else t.after
    let work := Trace.row 32 [z.1,z.2,p.x,p.y,p.x+p.w,p.y+p.h,old,new,1]
    ⟨l,old,new,work.join t.stats⟩

theorem visit_eq (p : Box) (q : List Cell) :
    let r := visit p q
    r.cells=q.filter (keep p) ∧ r.before=q.length ∧ r.after=r.cells.length ∧
    r.stats.steps=32*q.length+4 := by
  induction q with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨c,b,a,w⟩ := ih
    rw [visit]
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · rw [List.filter_cons,c]
    · exact congrArg Nat.succ b
    · rw [a]
      split <;> rfl
    · change 32+(visit p zs).stats.steps=32*(z::zs).length+4
      rw [w,List.length_cons]
      omega

private theorem row_le {t v : ℕ} {xs : List ℕ} (h : ∀ i∈xs,i≤v) :
    (Trace.row t xs).peak≤v := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons z zs ih =>
    exact max_le (h z List.mem_cons_self) (ih (fun i e => h i (List.mem_cons_of_mem z e)))

theorem visit_peak {q : List Cell} {p : Box} {v : ℕ} (bound : q.length≤v)
    (x : p.x+p.w≤v) (y : p.y+p.h≤v)
    (cells : ∀ z∈q, z.1≤v ∧ z.2≤v) : (visit p q).stats.peak≤v := by
  induction q with
  | nil => exact Nat.zero_le _
  | cons z zs ih =>
    have len := List.length_filter_le (keep p) zs
    have one : 1≤v := by rw [List.length_cons] at bound; omega
    have part := visit_eq p zs
    obtain ⟨c,b,a,_⟩ := part
    obtain ⟨l,r⟩ := cells _ List.mem_cons_self
    have prev := ih (by rw [List.length_cons] at bound; omega)
      (fun u h => cells u (List.mem_cons_of_mem _ h))
    rw [visit]
    dsimp only
    refine max_le (row_le ?_) prev
    rw [List.length_cons] at bound
    rw [b,a,c]
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    split <;> omega

theorem pass_budget (q : List Cell) (p : Box) (a b n : ℕ) (s : Letter) :
    let old := step a b s q (q.filter (keep p)) p n
    (visit p q).stats.steps+48≤old.steps := by
  change (visit p q).stats.steps+48≤64*(q.length+1)
  rw [(visit_eq p q).2.2.2]
  omega

private theorem member_le {x t : ℕ} {xs : List ℕ} (h : x∈xs) :
    x≤(Trace.row t xs).peak := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    change x≤max z (Trace.row t zs).peak
    rcases List.mem_cons.mp h with e|mem
    · exact e.le.trans (le_max_left _ _)
    · exact (ih mem).trans (le_max_right _ _)

theorem endpoints (q : List Cell) (p : Box) (a b n : ℕ) (s : Letter) :
    let t := step a b s q (q.filter (keep p)) p n
    q.length≤t.peak ∧ p.x+p.w≤t.peak ∧ p.y+p.h≤t.peak := by
  unfold step
  refine ⟨member_le ?_,member_le ?_,member_le ?_⟩ <;> simp

theorem path_peak {q : List Cell} {p : Box} {v : ℕ} (a b n : ℕ) (s : Letter)
    (bill : (step a b s q (q.filter (keep p)) p n).peak≤v)
    (cells : ∀ z∈q, z.1≤v ∧ z.2≤v) : (visit p q).stats.peak≤v := by
  obtain ⟨x,y,z⟩ := endpoints q p a b n s
  exact visit_peak (x.trans bill) (y.trans bill) (z.trans bill) cells

/-- A streaming implementation of the same charged step. The list
length and the number of survivors are part of the pass result. -/
def execute (a b : ℕ) : List Letter → List Cell → ℕ → Bool
  | [], q, n => decide (q=[] ∧ n=0)
  | _::_, [], _ => false
  | s::tail, z::zs, n =>
    let p := tile a b z s
    let r := visit p (z::zs)
    if cost s≤n ∧ r.after+p.w*p.h=r.before then
      execute a b tail r.cells (n-cost s)
    else false

theorem execute_eq (a b : ℕ) (w : List Letter) (q : List Cell) (n : ℕ) :
    execute a b w q n=(read a b w q n).1 := by
  induction w generalizing q n with
  | nil => rfl
  | cons s w ih =>
    cases q with
    | nil => rfl
    | cons z zs =>
      obtain ⟨keepEq,beforeEq,afterEq,_⟩ := visit_eq (tile a b z s) (z::zs)
      rw [execute,read]
      dsimp only
      rw [afterEq,beforeEq,keepEq]
      split
      · exact ih _ _
      · rfl

#print axioms visit_eq
#print axioms pass_budget
#print axioms path_peak
#print axioms execute_eq
end PalletLoading.Waste.RAM.Queue
