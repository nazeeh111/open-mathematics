import EightTests

/-!
# One extra edge between exterior vertices suffices

For the same six cells the obstruction disappears on adjoining any
one edge between different exterior labels. The path witnesses use
the actual face-adjacency dual within the core.
-/

namespace EightPoints.Tests
open ExteriorPath

def join (m n : Mark) (x y : V) : Prop :=
  adjacency x y ∨ (x = .ext m ∧ y = .ext n) ∨ (x = .ext n ∧ y = .ext m)

def label (k : Nat) := marks.getD k ((0,0,0),(0,0,0))

abbrev Row := Mark × Mark × List V

def crossings : List Row := [
  (label 0,label 1,[B,j 1,j 0,A,j 2,F,j 4,C,j 3,D,E,j 5]),
  (label 0,label 2,[B,j 1,A,j 2,j 0,C,j 3,D,E,j 5,F,j 4]),
  (label 0,label 3,[B,j 1,A,j 2,F,j 4,C,j 0,j 3,D,E,j 5]),
  (label 0,label 4,[B,j 1,A,j 2,F,j 4,j 0,C,j 3,D,E,j 5]),
  (label 0,label 5,[B,j 1,A,j 2,F,j 4,C,j 3,D,E,j 5,j 0]),
  (label 1,label 2,[B,j 1,j 2,A,j 0,C,j 3,D,E,j 5,F,j 4]),
  (label 1,label 3,[B,j 1,j 3,D,E,j 5,F,j 2,A,j 0,C,j 4]),
  (label 1,label 4,[B,j 1,j 4,C,j 3,D,E,j 5,F,j 2,A,j 0]),
  (label 1,label 5,[B,j 1,j 5,E,D,j 3,C,j 4,F,j 2,A,j 0]),
  (label 2,label 3,[B,j 1,A,j 2,j 3,D,E,j 5,F,j 4,C,j 0]),
  (label 2,label 4,[B,j 1,A,j 2,j 4,F,j 5,E,D,j 3,C,j 0]),
  (label 2,label 5,[B,j 1,A,j 0,C,j 3,D,E,j 5,j 2,F,j 4]),
  (label 3,label 4,[B,j 1,A,j 2,F,j 5,E,D,j 3,j 4,C,j 0]),
  (label 3,label 5,[D,j 3,j 5,E,B,j 1,A,j 2,F,j 4,C,j 0]),
  (label 4,label 5,[B,j 1,A,j 2,F,j 4,j 5,E,D,j 3,C,j 0])]

def joinedStep (m n : Mark) (x y : V) : Bool :=
  step x y || decide (x = .ext m ∧ y = .ext n) || decide (x = .ext n ∧ y = .ext m)

def joinedPath (m n : Mark) : List V → Bool
  | [] => true
  | [_] => true
  | x::y::xs => joinedStep m n x y && joinedPath m n (y::xs)

def checkRow (r : Row) : Bool :=
  let xs := r.2.2
  decide (xs.Perm (allNodes witness marks)) && decide xs.Nodup && joinedPath r.1 r.2.1 xs

theorem joined_ok {m n : Mark} {xs : List V} (h : joinedPath m n xs = true) :
    Walk (join m n) xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b xs =>
      rw [joinedPath,Bool.and_eq_true] at h
      refine ⟨?_,ih h.2⟩
      have e := h.1
      simp only [joinedStep,Bool.or_eq_true,decide_eq_true_eq] at e
      rcases e with (plain|x)|y
      · exact Or.inl (step_ok a b plain)
      · exact Or.inr (Or.inl x)
      · exact Or.inr (Or.inr y)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def matchRow (m n : Mark) (r : Row) : Bool :=
  (r.1 == m && r.2.1 == n) || (r.1 == n && r.2.1 == m)

theorem all_crossings :
    marks.all (fun m => marks.all (fun n => m == n || crossings.any (matchRow m n))) = true :=
  by decide

theorem find_row (m n : Mark) (hm : m ∈ marks) (hn : n ∈ marks) (ne : m ≠ n) :
    ∃ r ∈ crossings, (r.1 = m ∧ r.2.1 = n) ∨ (r.1 = n ∧ r.2.1 = m) := by
  have row := List.all_eq_true.mp (List.all_eq_true.mp all_crossings _ hm) _ hn
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,matchRow,Bool.and_eq_true] at row
  exact row.resolve_left ne

theorem crossings_ok : crossings.all checkRow = true := by decide

theorem each_crossing (m n : Mark) (hm : m ∈ marks) (hn : n ∈ marks) (ne : m ≠ n) :
    Hamilton (join m n) (allNodes witness marks) := by
  obtain ⟨⟨a,b,xs⟩,mem,orient⟩ := find_row m n hm hn ne
  have test : (decide (xs.Perm (allNodes witness marks)) &&
      decide xs.Nodup && joinedPath a b xs) = true :=
    List.all_eq_true.mp crossings_ok _ mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  refine ⟨xs,test.1.1,test.1.2,walk_mono ?_ (joined_ok test.2)⟩
  change (a = m ∧ b = n) ∨ (a = n ∧ b = m) at orient
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fun _ _ e => e
  intro x y e
  exact e.imp_right (fun h => h.symm)

#print axioms all_crossings
#print axioms crossings_ok
#print axioms each_crossing

end EightPoints.Tests
