import Trace

/-! A common unit-edge pairing identifies the same paper vertices in every
realization. This gives the box dimensions without assuming a distance list
or any metric uniqueness theorem. -/
namespace Nets.Grid

open Rim
variable {S : Paper} {b d : Box} {π ρ : S.V → Pt} {s : Int} {g f : Glue}

theorem Trace.identifies
    (v : Trace S d π s g) (k : Valid S.w s S.P g) (h : Trace S b ρ s f)
    (same : ∀ i, i<S.P → g.mate i=f.mate i)
    (i : Nat) (li : i<S.P) :
    ρ (S.slot s i)=ρ (S.slot s (g.last i)) := by
  by_cases e : g.last i=i
  · rw [e]
  have big := v.latest i li
  have diff := k.diff i li
  have part := k.ends S.hf (S.turn s) i li
  have next := k.adjacent S.hf (S.turn s) i (g.last i) li (v.lastLt _ li)
    (v.lastSame _ li).symm (by omega)
  have upper := v.lastLt _ li
  have p : g.mate i+1<S.P := by omega
  have b := h.across (g.mate i) (v.toSlot i li)
  rw [← same _ (v.toSlot _ li), v.invol i li] at b
  have u := k.across (g.mate i) p
  rw [v.invol _ li] at u
  rw [← b, ← u]
  exact v.identifies k h same _ p
termination_by S.P-i
decreasing_by omega

theorem Trace.finer
    (v : Trace S d π s g) (k : Valid S.w s S.P g) (h : Trace S b ρ s f)
    (same : ∀ i, i<S.P → g.mate i=f.mate i) : Finer π ρ := by
  intro x y e
  rcases v.interior _ _ e with rfl|⟨⟨i,li,rfl⟩,⟨j,lj,rfl⟩⟩
  · rfl
  · have m := v.lastEq _ _ li lj e
    exact (v.identifies k h same _ li).trans
      (by rw [m]; exact (v.identifies k h same _ lj).symm)

theorem Trace.transferCorners
    (v : Trace S d π s g) (h : Trace S b ρ s f)
    (le : Finer π ρ) (ge : Finer ρ π) :
    ∀ x, corner d (π x) → corner b (ρ x) := by
  intro x cx
  obtain ⟨i,li,rfl⟩ := v.singular x cx
  have a := v.link i li
  have u := h.link i li
  rw [if_pos cx] at a
  have id : prefixSum S.w s g (g.last i) S.P=prefixSum S.w s f (f.last i) S.P := by
    apply tally.ext
    intro j lj
    have e : g.last j=g.last i ↔ f.last j=f.last i := by
      constructor
      · intro e
        apply h.lastEq _ _ lj li
        apply le
        exact (v.same j lj).trans (by rw [e]; exact (v.same i li).symm)
      · intro e
        apply v.lastEq _ _ lj li
        apply ge
        exact (h.same j lj).trans (by rw [e]; exact (h.same i li).symm)
    simp only [e]
  rw [id,u] at a
  split at a
  · assumption
  · omega

def Represents (S : Paper) (r : Record) (d : Box) : Prop :=
  ∃ π g, SolidMap S d π ∧ Trace S d π r.start g ∧ Valid S.w r.start S.P g ∧
    r.mates=(List.range S.P).map g.mate

theorem Represents.unique {r : Record} (a : Represents S r d) (c : Represents S r b) :
    d=b := by
  obtain ⟨π,g,u,v,t,p⟩ := a
  obtain ⟨ρ,f,U,V,T,P⟩ := c
  have same : ∀ i, i<S.P → g.mate i=f.mate i := by
    intro i l
    have m := p.symm.trans P
    have hm := congrArg (fun q : List Nat => q[i]?) m
    simpa [List.getElem?_map, List.getElem?_range l,l] using hm
  have gi := v.finer t V same
  have fi := V.finer T v (fun i l => (same i l).symm)
  have d1 := compare u U gi fi (v.transferCorners V gi fi)
  have d2 := compare U u fi gi (V.transferCorners v fi gi)
  exact sameByArea (by omega) (by omega) U.sorted.1 (u.area.trans U.area.symm)

/-- Input conditions refer to physical vertex images, local edge and angle
    incidences and coverage. This theorem does not postulate tree structure,
    a bound on its size, or an oracle for recovering side lengths. -/
theorem grid_bound (S : Paper) : Few cap13 (FitsGrid S) := by
  apply Few.mono (n:=cap13*1) _ (by exact Nat.le_of_eq (Nat.mul_one cap13)) (fun _ h => h)
  apply Few.byCover (edgeBound S.w S.F S.P S.hf S.turn)
    (fun d r => Represents S r d)
  · intro d h
    obtain ⟨π,s,g,A,lo,hi,v,c⟩ := leafStart h
    exact ⟨⟨s,(List.range S.P).map g.mate⟩,⟨lo,hi,g,c,rfl⟩,π,g,A,v,c,rfl⟩
  · intro r _
    apply Few.unique
    exact fun _ _ a b => Represents.unique a.2 b.2

theorem less_than_googol (S : Paper) (l : List Box) (distinct : l.Nodup)
    (covers : ∀ d ∈ l, FitsGrid S d) : l.length < 10^100 := by
  obtain ⟨a,h,c⟩ := grid_bound S
  exact Nat.lt_of_le_of_lt (Nat.le_trans (nodup_size l a distinct
    (fun x hx => c x (covers x hx))) h) googol

theorem no_arbitrary_k :
    ¬ ∀ k : Nat, ∃ (S : Paper) (l : List Box),
       l.Nodup ∧ k ≤ l.length ∧ ∀ d ∈ l, FitsGrid S d := by
  intro all
  obtain ⟨S,l,h,le,c⟩ := all (10^100)
  exact Nat.not_lt_of_le le (less_than_googol S l h c)

#print axioms grid_bound
#print axioms less_than_googol
#print axioms no_arbitrary_k
end Nets.Grid
