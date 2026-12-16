import Std

/-! A certificate checker for a finite invariant of packed affine
relations. Bit 0 is the constant. A valuation is any normalized additive
functional, so it includes evaluating a row at a binary assignment. -/
namespace MoveTransfer
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

structure Assignment where
  eval : Nat → Bool
  const : eval 1 = true
  add : ∀ x y, eval (x ^^^ y) = (eval x ^^ eval y)

def Satisfies (a : Assignment) (rs : List Nat) := ∀ r ∈ rs, a.eval r=false

theorem Assignment.zero (a : Assignment) : a.eval 0=false := by
  simpa using a.add 1 1

theorem append {a : Assignment} {rs ss : List Nat} :
    Satisfies a (rs++ss) ↔ Satisfies a rs ∧ Satisfies a ss := by
  simp [Satisfies,List.mem_append,or_imp,forall_and]

def combination : List Nat → Nat → Nat
 | [],_ => 0
 | r::rs,m =>
   if m=0 then 0 else
   (if m.testBit 0 then r else 0) ^^^ combination rs (m >>> 1)

theorem combination_ok {a : Assignment} {rs : List Nat} (h : Satisfies a rs) (m : Nat) :
    a.eval (combination rs m)=false := by
  induction rs generalizing m with
  | nil => exact a.zero
  | cons r rs ih =>
    have first := h r (by simp)
    have rest : Satisfies a rs := fun i hi => h i (List.mem_cons_of_mem _ hi)
    rw [combination]
    split
    · exact a.zero
    · rw [a.add,ih rest]
      split <;> simp [a.zero,first]

/-- Shift by a whole pair of blocks, retaining the affine constant. -/
def shift (w r : Nat) : Nat := (r%2) + ((r/2) <<< (2*w+1))

def covers (w : Nat) (given : List Nat) : List Nat → List Nat → Bool
  | [],[] => true
  | r::rs,t::ts =>
    decide (r<2^(4*w+1)) && decide (combination given t=shift w r) && covers w given rs ts
  | _,_ => false

def overlaps (w : Nat) (a b : Assignment) :=
  ∀ r, r < 2^(4*w+1) → b.eval r=a.eval (shift w r)

theorem forward {w : Nat} {a b : Assignment} {given next : List Nat}
    (valid : Satisfies a given) (same : overlaps w a b)
    {cert : List Nat} (check : covers w given next cert=true) :
    Satisfies b next := by
  induction next generalizing cert with
  | nil => simp [Satisfies]
  | cons r rs ih =>
    cases cert with
    | nil => simp [covers] at check
    | cons t ts =>
      simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at check
      intro x hx
      rcases List.mem_cons.mp hx with left|right
      · rw [left,same r check.1.1,←check.1.2]
        exact combination_ok valid t
      · exact ih check.2 x right

def mkRow (i j : Nat) := (2 <<< i) ^^^ (2 <<< j)

def evenEnd (w : Nat) : List Nat :=
  (List.range w).map (fun i => mkRow (2*w+i) (w+i)) ++
  (List.range w).map (fun i => mkRow (3*w+i) i)

def oddEnd (w : Nat) : List Nat :=
  (List.range w).map (fun i => mkRow (2*w+i) (3*w+i)) ++
  (List.range w).map (fun i => mkRow (4*w+i) (w+i)) ++
  (List.range w).map (fun i => mkRow (5*w+i) i)

def Checked (w : Nat) (T R S : List Nat) : Prop :=
  ∃ (step : List Nat) (e o : Nat),
      covers w (R++T) S step=true ∧
      combination (R++evenEnd w) e=1 ∧
      combination (R++T++oddEnd w) o=1

def BadEnd (w : Nat) (T : List Nat) (a : Assignment) :=
  Satisfies a (evenEnd w) ∨ (Satisfies a T ∧ Satisfies a (oddEnd w))

def Path (w : Nat) (T : List Nat) : Assignment → Nat → Prop
 | a,0 => BadEnd w T a
 | a,k+1 => Satisfies a T ∧ ∃ b, overlaps w a b ∧ Path w T b k

theorem rejects {w : Nat} {T : List Nat} {L : List (List Nat)}
    (cycle : ∀ R ∈ L, ∃ S ∈ L, Checked w T R S) (k : Nat) (a : Assignment)
    (R : List Nat) (hr : R ∈ L) (start : Satisfies a R) :
    ¬Path w T a k := by
  induction k generalizing R a with
  | zero =>
    intro fin
    obtain ⟨S,_,_,e,o,_,even,odd⟩ := cycle R hr
    rw [Path] at fin
    rcases fin with ev|⟨t,od⟩
    · have z := combination_ok (append.mpr ⟨start,ev⟩) e
      rw [even,a.const] at z
      contradiction
    · have z := combination_ok (append.mpr ⟨append.mpr ⟨start,t⟩,od⟩) o
      rw [odd,a.const] at z
      contradiction
  | succ k ih =>
    intro walk
    rw [Path] at walk
    obtain ⟨t,b,over,rest⟩ := walk
    obtain ⟨S,hs,_,_,_,step,_,_⟩ := cycle R hr
    exact ih b S hs (forward (append.mpr ⟨start,t⟩) over step) rest

/-- A finite route to the invariant, also used for the nonrepeating prefix. -/
def Closed (w : Nat) (T : List Nat) (R : List Nat) :=
  ∀ k (a : Assignment), Satisfies a R → ¬Path w T a k

theorem assemble {w : Nat} {T : List Nat} {R : List Nat} {L : List (List Nat)}
    (cycle : ∀ X ∈ L, ∃ Y ∈ L, Checked w T X Y) (hr : R ∈ L) :
    Closed w T R := fun k a h => rejects cycle k a R hr h

#print axioms assemble
end MoveTransfer
