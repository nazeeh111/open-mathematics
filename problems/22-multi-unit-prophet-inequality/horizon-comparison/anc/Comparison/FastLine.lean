import Comparison.Drift

/-! Exact elimination of child intervals. At a switch between
opposite monotonicities one full test is retained. There is
no assumption of concavity or ordering of the child slopes. -/
namespace Prophet58.Encounter.Wait.Integer
set_option maxHeartbeats 4600000
set_option maxRecDepth 5900

def before (r b : Block) : Option Block → Bool
  | none => false
  | some a => joins a b && falls r b

def after (r b : Block) : List Block → Bool
  | [] => false
  | c::_ => joins b c && rises r b

def travel (r : Block) : Option Block → List Block → Bool
  | _, [] => true
  | prev, b::bs =>
    if after r b bs then travel r none bs
    else (before r b prev || r.test b) && travel r (some b) bs

def leftOK (r : Block) : Option Block → Prop
  | none => True
  | some a => r.test a = true

variable {a b c r : Block} {l : Option Block} {cs : List Block}

theorem before.apply (p : leftOK r l) (q : before r b l = true) : r.test b = true := by
  cases l with
  | none => simp [before] at q
  | some a =>
    simp only [before,Bool.and_eq_true] at q
    exact left_covers q.1 q.2 p

theorem after.apply (p : check r cs = true) (q : after r b cs = true) : r.test b = true := by
  cases cs with
  | nil => simp [after] at q
  | cons a as =>
    simp only [after,Bool.and_eq_true] at q
    simp only [check,List.all_cons,Bool.and_eq_true] at p
    exact right_covers q.1 q.2 p.1

theorem travel.correct (p : leftOK r l) :
    travel r l cs = true ↔ check r cs = true := by
  induction cs generalizing l with
  | nil => simp [travel,check]
  | cons b bs ih =>
    have base : check r (b::bs) = true ↔ r.test b = true ∧ check r bs = true := by
      simp [check]
    rw [travel,base]
    split
    next a =>
      rw [ih (l:=none) trivial]
      exact ⟨fun h => ⟨after.apply h a,h⟩,fun h => h.2⟩
    rw [Bool.and_eq_true,Bool.or_eq_true]
    constructor
    · rintro ⟨v,w⟩
      have e := v.elim (before.apply p) id
      exact ⟨e,(ih (l:=some b) e).mp w⟩
    rintro ⟨h,t⟩
    exact ⟨Or.inr h,(ih (l:=some b) h).mpr t⟩

def scan (r : Block) (cs : List Block) := travel r none cs

theorem scan.correct (r : Block) (cs : List Block) :
    scan r cs = true ↔ check r cs = true :=
  travel.correct (l:=none) trivial

#print axioms scan.correct
end Prophet58.Encounter.Wait.Integer
