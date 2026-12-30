import Unit
import Tally

/-! Work directly with unit perimeter edges. Slots 0,...,P-1 are vertices,
    numbered by traversal, and also denote the outgoing edges. The labeling
    'last' names the target vertex by the final time it occurs.
    This file proves each link has only one descent. No hypothesis on nesting
    or the existence of a tree is used. -/
namespace Nets
namespace Rim
structure Glue where
  mate : Nat → Nat
  last : Nat → Nat

def mass (w : Word) (s : Int) (i : Nat) := 2 - w (s+i)
def prefixSum (w : Word) (s : Int) (g : Glue) (z n : Nat) :=
  tally n (fun i => if g.last i = z then mass w s i else 0)
def tip (g : Glue) (i : Nat) : Int := if g.last i=i then 1 else 0
def close (g : Glue) (i : Nat) : Int := if g.mate i<i then 1 else 0

/-- Geometric input for one surface. We require an involution reversing
    each boundary edge and labels satisfying endpoint consistency.
    The chosen starting point is a leaf. Each surface vertex has three or
    four quadrants. Eight have three. -/
structure Valid (w : Word) (s : Int) (P : Nat) (g : Glue) : Prop where
  pos : 0<P
  toSlot : ∀ i, i<P → g.mate i<P
  invol : ∀ i, i<P → g.mate (g.mate i)=i
  diff : ∀ i, i<P → g.mate i≠i
  lastLt : ∀ i, i<P → g.last i<P
  latest : ∀ i, i<P → i≤g.last i
  same : ∀ i, i<P → g.last (g.last i)=g.last i
  across : ∀ i, i+1<P → g.last (i+1)=g.last (g.mate i)
  root : g.last 0=0
  seam : g.mate 0+1=P
  sector : ∀ i, i<P → -1 ≤ w (s+i) ∧ w (s+i) ≤ 1
  full : ∀ i, i<P → g.last i=i →
    prefixSum w s g i P=3 ∨ prefixSum w s g i P=4
  deficit : tally P (fun i => 4*tip g i - prefixSum w s g i P)=8

variable {w F : Word} {s : Int} {P : Nat} {g : Glue}

theorem tallyMass (hf : Prim w F) (s : Int) (P : Nat) :
    tally P (mass w s)=2*(P:Int) - (F (s+P)-F s) := by
  induction P with
  | zero => simp [tally]
  | succ P ih =>
    rw [tally,ih,mass,show s+↑(P+1:Nat)=s+P+1 by omega, hf]
    omega

theorem Valid.totalMass (v : Valid w s P g) :
    tally P (fun i => prefixSum w s g i P)=tally P (mass w s) := by
  let f := fun i j => if g.last j=i then mass w s j else 0
  change tally P (fun i => tally P (f i))=_
  rw [tally.exchange P P f]
  apply tally.ext
  intro j h
  exact (tally.unique (n:=P) (g.last j) (mass w s j)).trans (if_pos (v.lastLt j h))

theorem Valid.closeCount (v : Valid w s P g) :
    2*tally P (close g)=(P:Int) := by
  have c : tally P (fun i => close g i + close g (g.mate i))=tally P (fun _ => 1) := by
    apply tally.ext
    intro i h
    unfold close
    have d := v.diff i h
    rw [v.invol i h]
    split <;> split <;> omega
  rw [tally.add,tally.reindex g.mate v.toSlot v.invol,tally.const] at c
  omega

/-- If a vertex appears for the last time, its edge returns to an earlier
    slot, with one exception for the chosen start. -/
theorem Valid.oneWay (v : Valid w s P g) (i : Nat) (li : i<P)
    (h : g.last i=i) : i=0 ∨ g.mate i<i := by
  by_cases a : g.mate i+1<P
  · have b := v.across (g.mate i) a
    rw [v.invol i li,h] at b
    have := v.latest (g.mate i+1) a
    omega
  · have p := v.pos
    have e : g.mate i=g.mate 0 := by have := v.seam; have := v.toSlot i li; omega
    exact Or.inl (by rw [← v.invol i li,e,v.invol 0 p])

theorem Valid.ends (v : Valid w s P g) (hf : Prim w F) (turn : F (s+P)-F s=4)
    (i : Nat) (li : i<P) (c : g.mate i < i) : g.last i=i := by
  have a := v.deficit
  rw [tally.sub,tally.scale, v.totalMass,tallyMass hf,turn] at a
  have b := v.closeCount
  let root := fun i : Nat => if 0=i then (1:Int) else 0
  let spare := fun i => (root i+close g i)-tip g i
  have z : tally P spare=0 := by
    have e : tally P root=1 := (tally.unique 0 1).trans (if_pos v.pos)
    unfold spare
    rw [tally.sub,tally.add,e]
    omega
  have l : ∀ i, i<P → 0≤spare i := by
    intro j h
    have descent := v.oneWay j h
    simp only [spare,root,close,tip]
    split <;> split <;> split <;> omega
  have r := tally.sharp l z i li
  simp only [spare,root,close,tip,if_pos c] at r
  split at r <;> split at r <;> omega

/-- An edge closes at the last occurrence of a vertex. Its other end
    traces back to the first occurrence of that vertex. -/
theorem Valid.first (v : Valid w s P g) (hf : Prim w F) (turn : F (s+P)-F s=4)
    {a i : Nat} (la : a<P) (start : a<g.mate a)
    (li : i<P) (same : g.last i=g.mate a) : a+1≤i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => rw [v.root] at same; omega
    | succ j =>
      have l : j<P := by omega
      have eq := v.across j li
      rw [same] at eq
      have d := v.diff j l
      by_cases c : g.mate j<j
      · have u := ih (g.mate j) (by omega) (v.toSlot j l) eq.symm
        omega
      · have x := v.ends hf turn (g.mate j) (v.toSlot j l) (by rw [v.invol j l]; omega)
        rw [x] at eq
        have u : a=j := by rw [← v.invol a la,eq,v.invol j l]
        omega

/-- Boundary jumps move to the next occurrence of the same vertex
    in increasing order until they wrap. -/
theorem Valid.adjacent (v : Valid w s P g) (hf : Prim w F) (turn : F (s+P)-F s=4)
    (i j : Nat) (li : i<P) (lj : j<P) (same : g.last i=g.last j)
    (lt : i<j) : g.mate i+1 ≤ j := by
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    cases j with
    | zero => omega
    | succ t =>
      have l : t<P := by omega
      have r := v.across t lj
      rw [← same] at r
      have d := v.diff t l
      by_cases c : g.mate t<t
      · rcases Nat.lt_trichotomy (g.mate t) i with h|h|h
        · have bad := ih i lt (g.mate t) (v.toSlot t l) li r.symm h
          rw [v.invol t l] at bad
          omega
        · rw [← h,v.invol t l]; exact Nat.le_refl _
        · have q := ih (g.mate t) (by omega) i li (v.toSlot t l) r h
          omega
      · have e := v.ends hf turn (g.mate t) (v.toSlot t l) (by rw [v.invol t l]; omega)
        rw [e] at r
        have bad := v.first hf turn l (by omega) li r
        omega

end Rim
end Nets
