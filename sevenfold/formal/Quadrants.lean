import Incidence

/-! Group the initial quadrants of the oriented unit sides by image vertex.
    An interior paper vertex consumes all four quadrants of a flat target.
    Every other preimage is a boundary occurrence. -/
namespace Nets.Grid
open Rim
variable {S : Paper} {A : Patch S} {d : Box} {π : S.V → Pt} {s : Int} {P : Nat}

theorem one_at {a : Nat → Int} (pos : ∀ i, i<P → 0≤a i) (k : Nat)
    (l : k<P) (val : 1≤a k) : 1≤tally P a := by
  let h := fun i : Nat => if k=i then (1:Int) else 0
  have p : ∀ i, i<P → 0 ≤ a i-h i := by
    intro i li
    have u := pos i li
    unfold h
    split
    · rename_i e; subst i; omega
    · omega
  have t := tally.nonneg p
  rw [tally.sub,show tally P h=1 from (tally.unique k 1).trans (if_pos l)] at t
  omega

def rimCount (S : Paper) (π : S.V → Pt) (s : Int) (p : Pt) :=
  tally S.P (fun i => mass S.w s i * indicator (π (S.slot s i)) p)
def coreCount (A : Patch S) (π : S.V → Pt) (p : Pt) :=
  tally A.inner (fun i => indicator (π (A.core i)) p)

theorem Cover.budget (v : Cover A d π) (s : Int) (x : S.V) :
    rimCount S π s (π x)+4*coreCount A π (π x)=
       if corner d (π x) then 3 else 4 := by
  have h := v.link x
  have t := A.quadrants s (fun q => indicator (π q) (π x))
  exact t.symm.trans h

theorem rimNonneg (A : Patch S) (π : S.V → Pt) (s : Int) (p : Pt) (i : Nat) :
    0 ≤ mass S.w s i * indicator (π (S.slot s i)) p := by
  have k := A.turn (s+i)
  unfold mass indicator
  split <;> simp <;> omega

theorem coreNonneg (A : Patch S) (π : S.V → Pt) (p : Pt) (i : Nat) :
    0 ≤ indicator (π (A.core i)) p := by
  unfold indicator
  split <;> decide

theorem innerPositive {x : S.V} (A : Patch S) (π : S.V → Pt) (h : ¬ onRim S s x) :
    1 ≤ coreCount A π (π x) := by
  obtain ⟨i,l,e⟩ := A.interior s x h
  apply one_at (fun i _ => coreNonneg _ _ _ i) i l
  simp [indicator,e]

theorem rimPositive (A : Patch S) (π : S.V → Pt) (s : Int) (i : Nat) (l : i<S.P) :
    1 ≤ rimCount S π s (π (S.slot s i)) := by
  apply one_at (fun j _ => rimNonneg A _ _ _ j) i l
  have k := A.turn (s+i)
  simp [indicator,mass]
  omega

theorem Cover.singular (v : Cover A d π) (s : Int) (x : S.V) (h : corner d (π x)) :
    onRim S s x := by
  apply Classical.byContradiction
  intro bad
  have lo : 0≤rimCount S π s (π x) := tally.nonneg (fun i _ => rimNonneg A π s (π x) i)
  have high := v.budget s x
  rw [if_pos h] at high
  have ht := innerPositive A π bad
  omega

theorem Cover.otherOnRim (v : Cover A d π) (s : Int) (x y : S.V)
    (same : π x=π y) (ne : x≠y) : onRim S s x := by
  apply Classical.byContradiction
  intro bad
  have lo : 0≤rimCount S π s (π x) := tally.nonneg (fun i _ => rimNonneg A π s (π x) i)
  have high := v.budget s x
  have ht := innerPositive A π bad
  by_cases ey : onRim S s y
  · obtain ⟨i,li,rfl⟩ := ey
    have u := rimPositive A π s i li
    rw [← same] at u
    split at high <;> omega
  obtain ⟨i,hi,ei⟩ := A.interior s x bad
  obtain ⟨j,hj,ej⟩ := A.interior s y ey
  have ij : i≠j := by intro e; subst j; exact ne (ei.symm.trans ej)
  let a := fun k => indicator (π (A.core k)) (π x)
  let b := fun k => if i=k then (1:Int) else 0
  have p : ∀ k, k<A.inner → 0 ≤ a k-b k := by
    intro k _
    have u : 0≤a k := coreNonneg _ _ _ k
    unfold b
    split
    · rename_i e; subst k; simp [a,ei,indicator]
    · omega
  have j' : 1 ≤ a j-b j := by simp [b,a,ej,indicator,same,ij]
  have t := one_at p j hj j'
  have z : tally A.inner b=1 := (tally.unique i 1).trans (if_pos hi)
  rw [tally.sub,z] at t
  change 1 ≤ coreCount A π (π x)-1 at t
  split at high <;> omega

variable {g : Glue}

theorem Cover.massAt (v : Cover A d π) (a : Labels S π s g.last)
    (i : Nat) (l : i<S.P) :
    prefixSum S.w s g (g.last i) S.P = if corner d (π (S.slot s i)) then 3 else 4 := by
  have id : prefixSum S.w s g (g.last i) S.P=rimCount S π s (π (S.slot s i)) := by
    apply tally.ext
    intro j h
    have e : g.last j=g.last i ↔ π (S.slot s j)=π (S.slot s i) := by
      constructor
      · intro p; exact (a.same j h).trans (by rw [p];exact (a.same i l).symm)
      · exact a.classEq j i h l
    simp only [e,indicator]
    split <;> simp
  rw [id]
  have q := v.budget s (S.slot s i)
  have lo := rimPositive A π s i l
  have h : 0 ≤ coreCount A π (π (S.slot s i)) :=
    tally.nonneg (fun j _ => coreNonneg A π (π (S.slot s i)) j)
  split at q <;> split <;> first | contradiction | omega

end Nets.Grid
