import MachineControl

/-! Append one output bit using the track initially reserved for
the certificate. Its current length is in register j. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Block Bits

def Bank.append (m : Bank) (bit : Bool) := {m with cert := m.cert.push bit}

variable {n t d j : Nat} {b : Nat → Bool} {m : Bank}

def output (bit : Bool) (c : Cell n) (_ : Bool) := {c with guess := bit}

def append (n j : Nat) (bit : Bool) : Block (Cell n) :=
  ((seek (present j)).seq (one (output bit) .stay)).seq (back Cell.origin)

theorem append_cell (bit : Bool) (cnt : m.cert.size = d) :
    (Head.mk d (m.atCell n)).change (output bit (m.atCell n d) (b t)) .stay =
      ⟨d,(m.append bit).atCell n⟩ := by
  simp only [Head.change,Head.mk.injEq,move,true_and]
  funext i
  by_cases h : i = d
  · subst i
    simp [output,Bank.atCell,Bank.append,← cnt]
  · simp only [if_neg h,Bank.atCell,Bank.append,Cell.mk.injEq,true_and,and_true]
    by_cases hi : i < m.cert.size
    · simp [Array.getElem?_push,hi,Nat.ne_of_lt hi]
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi),
        Array.getElem?_eq_none (by rw [Array.size_push]; omega)]

theorem write_one (hj : j < n) (cnt : m.cert.size = m.reg j) (bit : Bool) :
    Executes (append n j bit) b t (m.start n) (4*m.reg j+3) ((m.append bit).start n) := by
  rw [show 4*m.reg j+3 = 2*m.reg j+1+1+(2*m.reg j+1) by omega]
  apply Executes.seq _ (back_home ((m.append bit).origin n))
  apply Executes.seq (register_end hj)
  rw [← append_cell (b := b) (t := t+(2*m.reg j+1)) bit cnt]
  exact executes_one (output bit) .stay

variable {X : Type} {B : X → Nat} {f : X → Bank}

theorem Works.write (bit : Bool) (h : PBound B (fun x => (f x).reg j))
    (cnt : ∀ x, (f x).cert.size = (f x).reg j) :
    Works B f (fun x => (f x).append bit) :=
  Works.of_steps (((PBound.kon _ 4).mul h).add (PBound.kon _ 3)) (j+1)
    (fun n => append n j bit) (fun _ hn x _ _ => write_one hn (cnt x) bit)

theorem Works.emit (k : Nat) (h : PBound B (fun x => (f x).reg j))
    (cnt : ∀ x, (f x).cert.size = (f x).reg j) :
    Works B f (fun x => (f x).append (decide ((f x).reg k ≠ 0))) := by
  apply (Works.zero k (Works.write false h cnt) (Works.write true h cnt)).congr
  intro x
  by_cases e : (f x).reg k = 0 <;> simp [e]

end ThreeRows.Bounded.Tableau.TapeMachine
