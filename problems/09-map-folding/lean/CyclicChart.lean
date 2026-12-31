import ChartRows
import PaperCriterion

/-!
# A Boolean decision procedure on the original bits

Compute one table on a doubled tape. Try *all* allowed first corners.
For each, try the second corner by splitting the remaining interval.
Only the mathematical specifications materialize subwords.
-/
namespace Morgan.Chart
open ThreeRows.Bounded.Bits ThreeRows.Rectangles
open ThreeRows.Bounded.Tableau Packed

def letters (w : Word) : Tape := fun j => symbol w (j%(2*columns w))

def divided (t : Tape) (b : Rows) (s : Slice) : Bool :=
  scan s.len fun k =>
    (s.letter t k == 3) && exterior b false (s.take k) &&
      exterior b true (s.drop (k+1))

def cut (w : Word) (b : Rows) (k : Nat) : Bool :=
  (symbol w k == 3) && (go w k == 1) &&
    divided (letters w) b ⟨k+1,2*columns w-1,false⟩

def localTest (w : Word) : Bool :=
  decide (0<columns w) && (w.size == 3*columns w-2) &&
    (List.range (columns w-1)).all fun i => vertex w i == 1

def accepts (w : Word) : Bool :=
  if localTest w then
    let m := 2*columns w
    let b := table (letters w) (2*m) m
    scan m (cut w b)
  else false

theorem divided_iff {t : Tape} {L n : Nat} {b : Rows} {s : Slice}
    (c : Correct t L n b) (h : s.Fits L) (l : s.len<n) :
    divided t b s=true ↔ ∃ u f, s.read t=u++3::f ∧
      DiskWords.Parts false u ∧ DiskWords.Parts true f := by
  simp only [divided,scan_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨k,i,⟨r,a⟩,d⟩
    refine ⟨_,_,?_,(c.ends false (s.take k) (h.take (by omega)) (by simp;omega)).mp a,
      (c.ends true (s.drop (k+1)) (h.drop (by omega)) (by simp;omega)).mp d⟩
    rw [s.pivot t i,r]
  rintro ⟨u,f,e,a,d⟩
  have q := congrArg List.length e
  simp only [Slice.size,List.length_append,List.length_cons] at q
  obtain ⟨x,y,z⟩ := Slice.middle e
  refine ⟨u.length,by omega,⟨y,?_⟩,?_⟩
  · apply (c.ends false _ (h.take (by omega)) (by simp;omega)).mpr
    rwa [x]
  apply (c.ends true _ (h.drop (by omega)) (by simp;omega)).mpr
  rwa [z]

theorem reads (w : Word) (i d : Nat) :
    Slice.read ⟨i,d,false⟩ (letters w) = perimeter w i d := by
  change segment (letters w) i d = _
  unfold segment perimeter
  apply List.ext_getElem
  · simp
  intro j _ _
  simp only [List.getElem_map,List.getElem_range',List.getElem_range,Nat.one_mul,letters]

theorem local_iff (w : Word) :
    localTest w=true ↔ 0<columns w ∧ w.size=3*columns w-2 ∧
      ∀ i, i+1<columns w → vertex w i=1 := by
  simp only [localTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.mem_range,and_assoc]
  simp only [show ∀ i, i<columns w-1 ↔ i+1<columns w from fun i => by omega]

theorem implements (w : Word) : accepts w=true ↔ intervalTest w := by
  change (if localTest w then
    scan (2*columns w) (cut w (table (letters w) (2*(2*columns w)) (2*columns w)))
    else false)=true ↔ _
  rw [intervalTest]
  by_cases h : localTest w=true
  · obtain ⟨p,q,r⟩ := (local_iff w).mp h
    rw [if_pos h,scan_true,and_iff_right p,and_iff_right q,and_iff_right r]
    apply exists_congr
    intro k
    apply and_congr_right
    intro i
    simp only [cut,Bool.and_eq_true,beq_iff_eq,and_assoc]
    let s : Slice := ⟨k+1,2*columns w-1,false⟩
    have f : s.Fits (2*(2*columns w)) := by unfold Slice.Fits s;dsimp only;omega
    have a := divided_iff (ready (letters w) _ (2*columns w)) f (by simp [s];omega)
    unfold s at a
    rw [reads] at a
    rw [a]
  rw [if_neg h]
  constructor
  · intro a;contradiction
  rintro ⟨p,q,r,_⟩
  exact False.elim (h ((local_iff w).mpr ⟨p,q,r⟩))

theorem accepts_iff (w : Word) : accepts w=true ↔ atHeight 2 w :=
  (implements w).trans (interval_correct w)

theorem machine_agreement (w : Word) : accepts w=true ↔ Boundary.marked w :=
  (accepts_iff w).trans (recognizes_two w).symm

theorem decides_in_P : Deterministic (fun w => accepts w=true) := by
  have e : (fun w => accepts w=true)=atHeight 2 := funext fun w => propext (accepts_iff w)
  rw [e]
  exact two_in_P

#print axioms accepts_iff
#print axioms machine_agreement
#print axioms decides_in_P
end Morgan.Chart
