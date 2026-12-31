import MeasuredRows

/-! An explicit cubic bound on the full schedule, including all cuts.
At each trial the non-loop work uses a fixed number of array accesses
and operations on indices, letters, Booleans and prefix sums. -/
namespace Morgan.Chart.Work
open ThreeRows.Bounded.Bits ThreeRows.Rectangles Packed

def checkLocal (w : Word) : Measured Bool :=
  let f := loop (columns w-1) (fun i => !(vertex w i == 1))
  ⟨decide (0<columns w) && (w.size == 3*columns w-2) && !f.value,f.visits+1⟩

theorem check_value (w : Word) :
    (checkLocal w).value=localTest w := by
  simp only [checkLocal,loop_value,localTest,scan]
  have a : ∀ (l : List Nat), (!(l.any fun i => !(vertex w i == 1))) =
      l.all fun i => vertex w i == 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.any_cons,List.all_cons,Bool.not_or,Bool.not_not,ih]
  rw [a]

def splitScan (t : Tape) (b : Rows) (s : Slice) :=
  loop s.len fun k =>
    (s.letter t k == 3) && exterior b false (s.take k) &&
      exterior b true (s.drop (k+1))

def atCut (w : Word) (b : Rows) (k : Nat) : Measured Bool :=
  let f := splitScan (letters w) b ⟨k+1,2*columns w-1,false⟩
  ⟨(symbol w k == 3) && (go w k == 1) && f.value,f.visits⟩

theorem cuts_value (w : Word) (b : Rows) (m : Nat) :
    (probe (atCut w b) m).value=scan m (cut w b) := by
  simp only [probe_value,atCut,splitScan,loop_value,cut,divided]
  rfl

theorem cuts_bound (w : Word) (b : Rows) (m : Nat) :
    (probe (atCut w b) m).visits≤m*(2*columns w+1) := by
  apply probe_bound
  intro i _
  simp only [atCut,splitScan,loop_visits]
  omega

def decision (w : Word) : Measured Bool :=
  let a := checkLocal w
  if a.value then
    let m := 2*columns w
    let b := computed (letters w) m
    let f := probe (atCut w b.value) m
    ⟨f.value,a.visits+b.visits+f.visits⟩
  else ⟨false,a.visits⟩

theorem decision_value (w : Word) : (decision w).value=accepts w := by
  simp only [decision,check_value,accepts,computed_value]
  split <;> simp only [cuts_value]

def allowance (m : Nat) :=
  m+1+(2*m+1+m*((2*m+1)*(6*m+1)+1))+m*(m+1)

theorem decision_bound (w : Word) : (decision w).visits ≤ allowance (2*columns w) := by
  have l : (checkLocal w).visits ≤ 2*columns w+1 := by
    simp only [checkLocal,loop_visits];omega
  rw [decision,allowance]
  dsimp only
  split
  · exact Nat.add_le_add (Nat.add_le_add l (computed_bound _ _)) (cuts_bound _ _ _)
  dsimp only
  omega

private theorem cube (m : Nat) : allowance m≤20*(m+1)^3 := by
  have p : 1≤m+1 := by omega
  have q : m+1≤(m+1)*(m+1) := by
    simpa using Nat.mul_le_mul_left (m+1) p
  have r : (m+1)*(m+1)≤(m+1)*(m+1)*(m+1) := by
    simpa using Nat.mul_le_mul_left ((m+1)*(m+1)) p
  have a : (2*m+1)*(6*m+1) ≤ 12*((m+1)*(m+1)) := by
    have e := Nat.mul_le_mul (show 2*m+1≤2*(m+1) by omega) (show 6*m+1≤6*(m+1) by omega)
    rw [Nat.mul_mul_mul_comm] at e
    exact e
  have b := Nat.mul_le_mul (show m≤m+1 by omega)
    (show (2*m+1)*(6*m+1)+1≤13*((m+1)*(m+1)) by omega)
  rw [Nat.mul_left_comm (m+1) 13,←Nat.mul_assoc (m+1)] at b
  have c := Nat.mul_le_mul_right (m+1) (show m≤m+1 by omega)
  rw [allowance,Nat.pow_succ,Nat.pow_two]
  omega

/-- All bit arrays, including rejected shapes. Here m = 2n, so at most
20(2n+1)^3 loop visits including all split positions and all rotations. -/
theorem scheduled_decision (w : Word) :
    (decision w).value=accepts w ∧
    ((decision w).value=true ↔ atHeight 2 w) ∧
    (decision w).visits≤20*(2*columns w+1)^3 :=
  ⟨decision_value w,by rw [decision_value];exact accepts_iff w,
   Nat.le_trans (decision_bound w) (cube _)⟩

#print axioms scheduled_decision
end Morgan.Chart.Work
