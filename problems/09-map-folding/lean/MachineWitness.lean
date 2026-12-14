import MachineRegisters

/-! On the first step tag cell zero. After computing a length on
track one, make a fresh binary choice for each certificate square.
The choice for square i occurs at absolute time t+2i+1. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Block Bits
variable {b : Nat → Bool} {n d t : Nat} {w : Word}

def raw (n : Nat) (a : Option Bool) : Cell n :=
  ⟨false,a,false,fun _ => false⟩

def root (w z : Word) : Bank := ⟨w,z,fun _ => 0⟩

def tag (n : Nat) : Block (Cell n) := one (fun c _ => {c with origin := true}) .stay

theorem tag_origin :
    Executes (tag n) b 0 ⟨0,fun i => raw n w[i]?⟩ 1 ((root w #[]).start n) := by
  have r := executes_one (x := ⟨0,fun i => raw n w[i]?⟩) (b := b) (t := 0)
    (fun c _ => {c with origin := true}) .stay
  refine Eq.mp (congrArg (fun y =>
    Executes (tag n) b 0 ⟨0,fun i => raw n w[i]?⟩ 1 y) ?_) r
  simp only [Head.change,Head.see,Bank.start,move,Head.mk.injEq,true_and]
  funext i
  cases i <;> simp [Bank.atCell,root,raw]

def sample (b : Nat → Bool) (t d : Nat) : Word := Array.ofFn fun i : Fin d => b (t+2*i.val+1)

theorem sample_size : (sample b t d).size = d := by simp [sample]

theorem sample_at {i : Nat} (h : i < d) :
    (sample b t d)[i]?.getD false = b (t+2*i+1) := by
  rw [Array.getElem?_eq_getElem (by rwa [sample_size])]
  simp [sample]

theorem sample_out {i : Nat} (h : d ≤ i) :
    (sample b t d)[i]?.getD false = false := by
  rw [Array.getElem?_eq_none (by rwa [sample_size])]
  rfl

theorem sample_tape (w z : Word) (t : Nat) (h : z.size ≤ d) :
    ∃ b, tape w (sample b t d) = tape w z := by
  let b := fun j : Nat => z[(j-(t+1))/2]?.getD false
  refine ⟨b,?_⟩
  funext k i a l
  match k with
  | 0 | 1 | _+3 => rfl
  | 2 =>
    change digit _ i = digit _ i
    unfold digit
    by_cases e : i < d
    · rw [sample_at e]
      dsimp only [b]
      rw [show (t+2*i+1-(t+1))/2 = i by omega]
    · rw [sample_out (Nat.le_of_not_lt e),Array.getElem?_eq_none (by omega)]
      rfl

def prepare (w z : Word) (d : Nat) := (root w z).set 1 d

def guess (n : Nat) : Block (Cell n) :=
  (scan (present 1) (fun c val => {c with guess := val})).seq (back Cell.origin)

theorem write_guess (hn : 1 < n) :
    Executes (guess n) b t ((prepare w #[] d).start n) (4*d+2)
      ((prepare w (sample b t d) d).start n) := by
  rw [show 4*d+2 = 2*d+1+(2*d+1) by omega]
  apply Executes.seq _ (back_home ((prepare w (sample b t d) d).origin n))
  apply scan_right
  · intro i hi
    simp [present_eq hn,prepare,hi]
  · simp [present_eq hn,prepare]
  · intro i hi
    simp [Bank.atCell,prepare,root,Bank.set,sample_at hi]
  · intro i hi
    simp [Bank.atCell,prepare,root,Bank.set,sample_out hi]

end ThreeRows.Bounded.Tableau.TapeMachine
