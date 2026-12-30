import EightPoints

/-!
# Seven oriented faces give an obstruction to a spanning path

The seven-term integer certificate uses the ordered coordinates and
marking of EightPoints.lean. Every sorted cell satisfies an exact identity
with a nonnegative, integral remainder. Summing is valid for any list
satisfying the oriented incidence equations. No triangulation list or
search algorithm enters the proof.
-/

namespace EightPoints
open ExteriorPath

abbrev Form := List (Face × Int)

def lhs (W : Form) (t : Tet) : Int :=
  total (fun e => e.2 * incidence e.1 t) W

def rhs (W : Form) : Int :=
  total (fun e => e.2 * required e.1) W

def lossForm : Form :=
  [((1,2,3),-1),((1,2,4),-1),((1,3,5),1),((1,4,5),1),
   ((2,3,6),-1),((2,4,6),-1),((3,5,6),1)]

/-- Inward signs of the twelve marked faces. -/
def hullForm : Form :=
  [((0,1,2),1),((0,1,3),-1),((0,2,3),1),((1,2,4),-1),
   ((1,3,5),1),((1,4,7),-1),((1,5,7),1),((2,3,6),-1),
   ((2,4,7),1),((2,6,7),-1),((3,5,7),-1),((3,6,7),1)]

def exceptional : List Tet :=
  [(0,1,4,5),(0,2,4,6),(0,3,5,6),(1,2,3,7),
   (1,4,5,6),(2,4,5,6),(3,4,5,6)]

def charged : List Tet :=
  [(0,1,2,3),(1,2,4,7),(1,3,5,7),(2,3,6,7),
   (0,1,2,4),(0,1,3,5),(0,2,3,6),(1,4,5,7),(2,4,6,7),(3,5,6,7)]

def nominal (t : Tet) : Int := (shell.filter (owns t)).length

def loss (t : Tet) : Int := nominal t - slots t

def extra (t : Tet) : Int := if exceptional.contains t then 1 else 0

def registered (W : Form) : Bool :=
  W.all fun e => faces.contains e.1

/-- Linearity of an arbitrary signed-face certificate. -/
theorem evaluate (W : Form) (well : registered W = true)
    {T : List Tet} (balance : Balanced T) :
    total (lhs W) T = rhs W := by
  induction W with
  | nil =>
    have zero (ts : List Tet) : total (lhs []) ts = 0 := by
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        rw [total,ih,Int.add_zero]
        rfl
    exact zero T
  | cons e W ih =>
    have ok : faces.contains e.1 = true ∧ registered W = true :=
      (Bool.and_eq_true _ _).mp well
    have row := balance.boundary _ (List.contains_iff_mem.mp ok.1)
    have split (ts : List Tet) :
        total (lhs (e::W)) ts =
          e.2 * total (incidence e.1) ts + total (lhs W) ts := by
      induction ts with
      | nil => rw [total,total,total,Int.mul_zero,Int.add_zero]
      | cons t ts step =>
        rw [total,step,total,total,Int.mul_add]
        have peel : lhs (e::W) t = e.2 * incidence e.1 t + lhs W t := rfl
        rw [peel]
        omega
    rw [split T,row,ih ok.2]
    rfl

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem registered_forms :
    registered hullForm = true ∧ registered lossForm = true := by decide

theorem value_forms : rhs hullForm = 12 ∧ rhs lossForm = 3 := by decide

/-- Equality, rather than a weaker capacity bound, makes the slack
and the ten cells responsible for a lost incidence explicit. -/
def test (t : Tet) : Bool :=
  (nominal t == lhs hullForm t) &&
  (loss t == lhs lossForm t + extra t) &&
  (loss t == if charged.contains t then 1 else 0)

theorem all_tests : cells.all test = true := by decide

theorem cell_law {t : Tet} (valid : Sorted t) :
    nominal t = lhs hullForm t ∧
    loss t = lhs lossForm t + extra t ∧
    loss t = if charged.contains t then 1 else 0 := by
  have h := List.all_eq_true.mp all_tests t (sorted_mem valid)
  simp only [test,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem sum_identity (T : List Tet) (valid : ∀ t ∈ T, Sorted t) :
    total slots T + total extra T =
      total (lhs hullForm) T - total (lhs lossForm) T := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun u hu => valid u (.tail _ hu))
    obtain ⟨n,l,_⟩ := cell_law (valid t (.head _))
    unfold loss at l
    rw [total,total,total,total]
    omega

theorem extra_nonnegative (T : List Tet) : 0 ≤ total extra T := by
  induction T with
  | nil => exact Int.le_refl 0
  | cons t ts ih =>
    rw [total]
    have pos : 0 ≤ extra t := by unfold extra; split <;> decide
    omega

/-- The maximum of nine is independent of the choice of filling. -/
theorem sharp_identity {T : List Tet} (balance : Balanced T) :
    total slots T + total extra T = 9 := by
  rw [sum_identity T balance.sorted,evaluate hullForm registered_forms.1 balance,
    evaluate lossForm registered_forms.2 balance,value_forms.1,value_forms.2]
  rfl

theorem at_most_nine {T : List Tet} (balance : Balanced T) : total slots T ≤ 9 := by
  have eq := sharp_identity balance
  have pos := extra_nonnegative T
  omega

/-- Even adding every possible core-to-core edge leaves no spanning path. -/
theorem no_path_clique {T : List Tet} (balance : Balanced T) :
    ¬ Hamilton (allowed touches) (allNodes T marks) := by
  intro path
  have low : 2*(marks.length : Int) - 2 ≤ total slots T :=
    needed (fun _ _ edge => edge) path
  rw [count.2.2] at low
  have high := at_most_nine balance
  omega

/-- The actual face-adjacency dual with six paired exterior vertices
has no Hamiltonian path. The choice of endpoints is unrestricted. -/
theorem no_path {T : List Tet} (balance : Balanced T) :
    ¬ Hamilton adjacency (allNodes T marks) := by
  rintro ⟨xs,perm,nd,chain⟩
  exact no_path_clique balance ⟨xs,perm,nd,walk_mono weak chain⟩

#print axioms evaluate
#print axioms value_forms
#print axioms all_tests
#print axioms cell_law
#print axioms sharp_identity
#print axioms at_most_nine
#print axioms no_path_clique
#print axioms no_path

end EightPoints
