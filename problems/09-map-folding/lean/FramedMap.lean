import FramePositions
import GroupedInput

/-!
# The framed language on all bit strings

A code for an invalid pair is rejected. A bit string outside the
encoder's range is rejected too. One need not search for delimiters.
The total length gives the only possible width of a well-shaped map.
Read its prospective data bits and check that re-encoding them
reproduces the entire input, including the header and all tags.
-/
namespace MapFormats
open ThreeRows.Bounded.Bits TwoRows

def framed (h : Nat) (z : Word) : Prop :=
  ∃ n a, wire n a=z ∧ grouped h n a

theorem framed_wire (h n : Nat) (a : List Bool) :
    framed h (wire n a) ↔ grouped h n a := by
  constructor
  · rintro ⟨m,b,e,t⟩
    obtain ⟨rfl,rfl⟩ := frame_injective e
    exact t
  exact fun t => ⟨n,a,rfl,t⟩

/-- Encode a raw word. On a malformed length use the code for (0,[]). -/
def writeFrame (h : Nat) (w : Word) : Word :=
  let r := record h w
  wire r.1 r.2

theorem write_iff (h : Nat) (w : Word) :
    framed h (writeFrame h w) ↔ paperLanguage h w := by
  simp only [writeFrame,framed_wire,record_iff]

def guess (h : Nat) (z : Word) :=
  (z.size+3*h-1)/(2+3*(2*h-1))

def inspect (h n : Nat) (z : Word) : Word :=
  Array.ofFn fun k : Fin (count h n) =>
    !(z[2*n+2+3*listIndex h n k.val]?.getD false)

def wrap (h n : Nat) (w : Word) := wire n (group h n w)

def readFrame (h : Nat) (z : Word) : Word :=
  let n := guess h z
  let w := inspect h n z
  if 0<h ∧ 0<n ∧ z=wrap h n w then w else #[]

@[simp] theorem inspect_size (h n : Nat) (z : Word) :
    (inspect h n z).size=count h n := by simp [inspect]

variable {h n : Nat} {a : List Bool} {w z : Word}

theorem guess_wire (hp : 0<h) (np : 0<n) (l : a.length=count h n) :
    guess h (wire n a)=n := by
  have sz := (sizes hp np).2
  have eq : (wire n a).size+3*h-1=(2+3*(2*h-1))*n := by
    rw [wire_size,l,Nat.add_mul,Nat.mul_assoc]
    omega
  rw [guess,eq,Nat.mul_div_cancel_left _ (by omega)]

theorem inspect_wire (hp : 0<h) (np : 0<n) (l : a.length=count h n) :
    inspect h n (wire n a)=scatter h n a := by
  apply Array.ext
  · rw [inspect_size,scatter_size]
  intro i hi _
  rw [inspect_size] at hi
  have t : listIndex h n i<a.length := l ▸ (from_raw hp np hi).1
  simp only [inspect,scatter,Array.getElem_ofFn,data_at n t]

theorem read_wire (hp : 0<h) (np : 0<n) (l : a.length=count h n) :
    readFrame h (wire n a)=scatter h n a := by
  simp only [readFrame,guess_wire hp np l,inspect_wire hp np l,wrap,
    regroup hp np l,hp,np,true_and,ite_true]

theorem read_write (hp : 0<h) (np : 0<n) (l : w.size=count h n) :
    readFrame h (writeFrame h w)=w := by
  simp only [writeFrame,record,width hp np l,
    if_pos (show 0<h ∧ 0<n ∧ w.size=count h n from ⟨hp,np,l⟩),
    read_wire hp np (group_length h n w),ungroup hp np l]

theorem read_shorter (h : Nat) (z : Word) : (readFrame h z).size≤z.size := by
  rw [readFrame]
  split
  next ok =>
    have s := congrArg Array.size ok.2.2
    simp only [wrap,wire_size,group_length] at s
    rw [inspect_size]
    omega
  next => simp

theorem read_iff (r : 2≤h) (z : Word) :
    paperLanguage h (readFrame h z) ↔ framed h z := by
  constructor
  · rw [readFrame]
    split
    next ok =>
      intro good
      exact ⟨_,_,ok.2.2.symm,(raw_iff ok.1 ok.2.1 (inspect_size _ _ _)).mpr good⟩
    next =>
      intro bad
      rw [physical_input] at bad
      have len : 0 < (0+h)/(2*h-1) := bad.2.1
      rw [Nat.div_eq_of_lt (by omega)] at len
      omega
  rintro ⟨n,a,rfl,g⟩
  rw [read_wire g.1 g.2.1 g.2.2.1]
  exact (list_iff g.1 g.2.1 g.2.2.1).mp g

theorem parsed (n : Nat) (a : List Bool) :
    Morgan.Chart.accepts (readFrame 2 (wire n a))=true ↔ grouped 2 n a := by
  rw [finite_decision,read_iff (Nat.le_refl 2),framed_wire]

#print axioms read_write
#print axioms write_iff
#print axioms read_iff
end MapFormats
