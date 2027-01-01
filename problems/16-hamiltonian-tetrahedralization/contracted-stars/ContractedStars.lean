import Std

/-!
# An independent set of stars misses a triangle in every eight columns

The two bits in a state mark the pivot and end site of one advancing side.
A short step adds one triangle. A long step adds three. A defect is a
triangle with other than one marked corner or a rung with both ends marked.
The lower bound even permits marks that do not give an independent set.
The final example checks two defects and no conflicts in a complete band.
-/

namespace ContractedStars
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

abbrev State := Bool × Bool
abbrev Marks := Bool × Bool × Bool
abbrev Rule := Bool × Bool
abbrev Pick := Marks × Marks

def bad (p q r : Bool) : Nat :=
  if p.toNat + q.toNat + r.toNat == 1 then 0 else 1

def nextSide (s : State) (w : Bool) (m : Marks) : State :=
  if w then (m.2.1, m.2.2) else (s.1, m.1)

def loss (s : State) (w : Bool) (m : Marks) : Nat :=
  bad s.1 s.2 m.1 +
    if w then bad s.1 m.1 m.2.1 + bad m.2.1 m.1 m.2.2 else 0

def clean (s : State) (w : Bool) (m : Marks) : Bool :=
  let ok := fun a b c : Bool => decide (a.toNat + b.toNat + c.toNat ≤ 1)
  ok s.1 s.2 m.1 && (!w || (ok s.1 m.1 m.2.1 && ok m.2.1 m.1 m.2.2))

def forced (s : State) (w : Bool) : State :=
  if w then (s.2, s.1) else (s.1, !(s.1 || s.2))

theorem uniqueStep (s : State) (w : Bool) (m : Marks) :
    loss s w m = 0 → nextSide s w m = forced s w := by
  rcases s with ⟨a,b⟩
  rcases m with ⟨c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases w <;>
    decide +kernel

def safe (s t : State) : Bool := !(s.2 && t.2)

def survives (s t : State) : List Rule → Bool
  | [] => safe s t
  | r :: rs => safe s t && survives (forced s r.1) (forced t r.2) rs

def penalty (s t : State) : List Rule → List Pick → Nat
  | [], [] => (!safe s t).toNat
  | r :: rs, m :: ms =>
      (!safe s t).toNat + loss s r.1 m.1 + loss t r.2 m.2 +
        penalty (nextSide s r.1 m.1) (nextSide t r.2 m.2) rs ms
  | _, _ => 1

theorem zeroImpliesSurvival (s t : State) (rs : List Rule) (ms : List Pick) :
    penalty s t rs ms = 0 → survives s t rs = true := by
  induction rs generalizing s t ms with
  | nil =>
    cases ms with
    | nil => cases z : safe s t <;> simp [penalty, survives, z]
    | cons => simp [penalty]
  | cons r rs ih =>
    cases ms with
    | nil => simp [penalty]
    | cons m ms =>
      intro h
      rw [penalty] at h
      have a : safe s t = true := by
        cases z : safe s t
        · simp [z] at h
        · rfl
      have b := uniqueStep s r.1 m.1 (by omega)
      have c := uniqueStep t r.2 m.2 (by omega)
      rw [survives, a, ← b, ← c]
      exact Bool.and_eq_true_iff.mpr ⟨rfl, ih _ _ ms (by omega)⟩

def rules : List Rule :=
  [(false,true), (true,false), (true,true), (false,true),
   (true,true), (true,false), (false,true), (true,true)]

def stage (swap : Bool) := if swap then rules.map Prod.swap else rules

theorem noStage (s t : State) (swap : Bool) :
    survives s t (stage swap) = false := by
  rcases s with ⟨a,b⟩
  rcases t with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases swap <;> decide +kernel

theorem oneMiss (s t : State) (swap : Bool) (ms : List Pick) :
    1 ≤ penalty s t (stage swap) ms := by
  by_cases h : penalty s t (stage swap) ms = 0
  · have z := zeroImpliesSurvival s t (stage swap) ms h
    rw [noStage] at z
    contradiction
  · omega

def empty : State := (false, false)
def closes (s t : State) : List Rule → List Pick → Bool
  | [], [] => s == empty && t == empty
  | r :: rs, m :: ms =>
      safe s t && clean s r.1 m.1 && clean t r.2 m.2 &&
        closes (nextSide s r.1 m.1) (nextSide t r.2 m.2) rs ms
  | _, _ => false

def exampleMarks : List Pick :=
  [
   ((true, false, false), (true, false, false)),
   ((false, true, false), (false, false, false)),
   ((false, false, true), (true, false, false)),
   ((false, false, false), (true, false, false)),
   ((true, false, false), (true, false, false)),
   ((true, false, false), (true, false, false)),
   ((true, false, false), (false, true, false)),
   ((false, true, false), (false, false, true)),
   ((false, false, true), (false, false, false)),
   ((false, false, false), (true, false, false)),
   ((true, false, false), (true, false, false)),
   ((true, false, false), (true, false, false)),
   ((true, false, false), (false, true, false)),
   ((false, false, false), (false, false, true)),
   ((true, false, false), (false, false, false)),
   ((true, false, false), (true, false, false))]

theorem exampleCloses :
    closes empty empty (rules ++ rules.map Prod.swap) exampleMarks = true := by
  decide +kernel

theorem twoMisses :
    penalty empty empty (rules ++ rules.map Prod.swap) exampleMarks = 2 := by
  decide +kernel

#print axioms uniqueStep
#print axioms zeroImpliesSurvival
#print axioms noStage
#print axioms oneMiss
#print axioms exampleCloses
#print axioms twoMisses

end ContractedStars
