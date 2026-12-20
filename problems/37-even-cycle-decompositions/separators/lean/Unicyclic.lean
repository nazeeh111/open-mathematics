import Branches

/-! A closed walk through the four states at the positions of the cycle. -/
namespace Branches

set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

/-- The relation carried by a table entry is a lower bound. -/
private theorem soundStep : ∀ (r : Fin 40) (a b : Q),
    (item (next r a b)).odd = (!(item r).odd) ∧
    (item (next r a b)).split = ((item r).split ^^ (parity a ^^ parity b)) ∧
    ∀ (i j : Q), ((item (next r a b)).mat.row i).testBit j.val = true →
      ∃ k : Q, ((item r).mat.row i).testBit k.val = true ∧
        ((port a b).row k).testBit j.val = true := by
  decide +kernel

private theorem close : ∀ r : Fin 40, (item r).odd = true →
    (item r).split = false → ∃ i : Q, ((item r).mat.row i).testBit i.val = true := by
  decide +kernel

def Run (r : Fin 40) : List Pair → Fin 40
  | [] => r
  | t :: ts => Run (next r (value t.1) (value t.2)) ts

def Span : List Pair → Q → Q → Prop
  | [], i, j => i = j
  | t :: ts, i, j => ∃ k, Realized t i k ∧ Span ts k j

def spl : List Pair → Bool
  | [] => false
  | t :: ts => Split t ^^ spl ts

def odd : List Pair → Bool
  | [] => false
  | _ :: ts => !(odd ts)

private theorem estimate (ts : List Pair) (r : Fin 40) :
    (item (Run r ts)).odd = ((item r).odd ^^ odd ts) ∧
    (item (Run r ts)).split = ((item r).split ^^ spl ts) ∧
    ∀ i j, Holds (item (Run r ts)).mat i j →
      ∃ k, Holds (item r).mat i k ∧ Span ts k j := by
  induction ts generalizing r with
  | nil =>
    refine ⟨?_,?_,fun i j h => ⟨j,h,rfl⟩⟩
    · simp [Run,odd]
    · simp [Run,spl]
  | cons t ts ih =>
    have m := soundStep r (value t.1) (value t.2)
    obtain ⟨a,b,c⟩ := ih (next r (value t.1) (value t.2))
    rw [Run,odd,spl]
    refine ⟨?_,?_,?_⟩
    · rw [a,m.1]
      exact (show ∀ x y : Bool, ((!x) ^^ y) = (x ^^ (!y)) by decide) _ _
    · rw [b,m.2.1,(tree t.1).1,(tree t.2).1]
      exact (show ∀ x y z : Bool, (x ^^ y ^^ z) = (x ^^ (y ^^ z)) by decide)
        _ (Split t) _
    · intro i j h
      obtain ⟨k,w,s⟩ := c i j h
      obtain ⟨v,u,p⟩ := m.2.2 i k w
      exact ⟨v,u,k,atPort t v k p,s⟩

/-- Start at a split position. In the normalized coordinates the
two messages there are (0,0) and (0,1). -/
theorem cycle (t : Pair) (ts : List Pair) (a : value t.1 = 0)
    (b : value t.2 = 2) (len : odd (t :: ts) = true)
    (par : spl (t :: ts) = false) : ∃ i, Span (t :: ts) i i := by
  have h : Split t = true := by
    rw [Split,← (tree t.1).1,← (tree t.2).1,a,b]
    decide
  have u : (item start).mat = port 0 2 := by decide +kernel
  have v : (item start).split = true := by decide +kernel
  have w : (item start).odd = true := by decide +kernel
  obtain ⟨l,m,c⟩ := estimate ts start
  rw [spl,h] at par
  have d : (item (Run start ts)).odd = true := by
    rw [l,w]; simpa [odd] using len
  have e : (item (Run start ts)).split = false := by
    rw [m,v]; exact par
  obtain ⟨i,p⟩ := close _ d e
  obtain ⟨k,q,z⟩ := c i i p
  rw [u,← a,← b] at q
  exact ⟨i,k,atPort t i k q,z⟩

end Branches
