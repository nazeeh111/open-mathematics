import Geometry

/-! A trace uses spatial images of the paper vertices. It only needs the
    two incidences of each boundary edge and the angles of complete vertex
    links, regardless of the starting position on the perimeter. -/
namespace Nets.Grid
open Rim
variable {S : Paper} {b d : Box} {π ρ : S.V → Pt} {s : Int} {g f : Glue}

def onRim (S : Paper) (s : Int) (x : S.V) :=
  ∃ i, i<S.P ∧ S.slot s i=x

/-- These conditions are unchanged by renumbering the perimeter cyclically.
    g.last i is the largest index with the same spatial vertex as slot i.
    The labels need not be the same for distinct boxes. -/
structure Trace (S : Paper) (d : Box) (π : S.V → Pt) (s : Int) (g : Glue) : Prop where
  toSlot : ∀ i, i<S.P → g.mate i<S.P
  invol : ∀ i, i<S.P → g.mate (g.mate i)=i
  diff : ∀ i, i<S.P → g.mate i≠i
  lastLt : ∀ i, i<S.P → g.last i<S.P
  latest : ∀ i, i<S.P → i≤g.last i
  same : ∀ i, i<S.P → π (S.slot s i) = π (S.slot s (g.last i))
  lastEq : ∀ i j, i<S.P → j<S.P → π (S.slot s i)=π (S.slot s j) → g.last i=g.last j
  across : ∀ i, i<S.P → π (S.slot s (i+1))=π (S.slot s (g.mate i))
  sector : ∀ i, i<S.P → -1 ≤ S.w (s+i) ∧ S.w (s+i) ≤ 1
  link : ∀ i, i<S.P →
    prefixSum S.w s g (g.last i) S.P = if corner d (π (S.slot s i)) then 3 else 4
  deficit : tally S.P (fun i => 4*tip g i - prefixSum S.w s g i S.P)=8
  singular : ∀ x, corner d (π x) → onRim S s x
  interior : ∀ x y, π x=π y → x=y ∨ onRim S s x ∧ onRim S s y

def FitsGrid (S : Paper) (d : Box) :=
  ∃ π, SolidMap S d π ∧ ∀ s : Int, 0≤s → s<S.P → ∃ g, Trace S d π s g

theorem Trace.lastSame (v : Trace S d π s g) (i : Nat) (l : i<S.P) :
    g.last (g.last i)=g.last i :=
  (v.lastEq _ _ l (v.lastLt _ l) (v.same i l)).symm

theorem occupancy (g : Glue) (P : Nat) (h : ∀ i, i<P → g.last i<P) :
    tally P (fun z => tally P (fun i => if g.last i=z then (1:Int) else 0)) = P := by
  rw [tally.exchange P P (fun z i => if g.last i=z then (1:Int) else 0)]
  have a : tally P (fun _ => (1:Int))=P := by simp [tally.const]
  refine Eq.trans (tally.ext ?_) a
  intro i l
  rw [tally.unique,if_pos (h i l)]

theorem Trace.single (v : Trace S d π s g) :
    ∃ i, i<S.P ∧ ∀ j, j<S.P → π (S.slot s j)=π (S.slot s i) → j=i := by
  have size : 2*tally S.P (tip g)=(S.P:Int)+2 := by
    have eq : tally S.P (fun i => prefixSum S.w s g i S.P) = tally S.P (mass S.w s) := by
      let f := fun i j => if g.last j=i then mass S.w s j else 0
      change tally S.P (fun i => tally S.P (f i))=_
      rw [tally.exchange S.P S.P f]
      apply tally.ext
      intro j h
      exact (tally.unique (n:=S.P) (g.last j) (mass S.w s j)).trans (if_pos (v.lastLt j h))
    have k := v.deficit
    rw [tally.sub,tally.scale,eq,tallyMass S.hf,S.turn] at k
    omega
  apply Classical.byContradiction
  intro no
  let n := fun z => tally S.P (fun i => if g.last i=z then (1:Int) else 0)
  have big : ∀ z, z<S.P → 0≤n z - 2*tip g z := by
    intro z l
    unfold tip
    split
    next e =>
      have ex : ∃ j, j<S.P ∧ π (S.slot s j)=π (S.slot s z) ∧ j≠z := by
        apply Classical.byContradiction
        intro bad
        exact no ⟨z,l,fun j h eq => Classical.byContradiction (fun ne => bad ⟨j,h,eq,ne⟩)⟩
      obtain ⟨j,h,eq,ne⟩ := ex
      have u := (v.lastEq j z h l eq).trans e
      let p := fun i : Nat => if g.last i=z then (1:Int) else 0
      let a := fun i : Nat => if z=i then (1:Int) else 0
      let b := fun i : Nat => if j=i then (1:Int) else 0
      have le : ∀ i, i<S.P → 0≤p i-(a i+b i) := by
        intro i _
        by_cases t : z=i
        · subst i; simp [p,a,b,ne,e]
        by_cases k : j=i
        · subst i; simp [p,a,b,t,u]
        simp only [p,a,b,if_neg t,if_neg k]
        split <;> omega
      have pos := tally.nonneg le
      rw [tally.sub,tally.add] at pos
      have x : tally S.P a=1 := (tally.unique z 1).trans (if_pos l)
      have y : tally S.P b=1 := (tally.unique j 1).trans (if_pos h)
      change 0≤tally S.P p - 2*1
      omega
    next =>
      rw [Int.mul_zero,Int.sub_zero]
      apply tally.nonneg
      intro i _
      split <;> omega
  have e := tally.nonneg big
  have o : tally S.P n=S.P := occupancy g S.P v.lastLt
  rw [tally.sub,tally.scale,o] at e
  omega

theorem Trace.rooted (v : Trace S d π s g)
    (only : ∀ i, i<S.P → π (S.slot s i)=π (S.slot s 0) → i=0) :
    Valid S.w s S.P g := by
  have l : g.last 0=0 := only _ (v.lastLt _ S.pos) (v.same _ S.pos).symm
  have endEq : S.slot s (S.P-1+1)=S.slot s 0 := by
    simp only [Paper.slot,show S.P-1+1=S.P by have := S.pos; omega,
               S.periodic,Int.ofNat_zero,Int.add_zero]
  have z : g.mate 0 + 1 = S.P := by
    have p := S.pos
    have b := v.across (S.P-1) (by omega)
    rw [endEq] at b
    have a := only _ (v.toSlot _ (by omega)) b.symm
    rw [← a,v.invol _ (by omega)]
    omega
  refine ⟨S.pos,v.toSlot,v.invol,v.diff,v.lastLt,v.latest,v.lastSame,?_,l,z,v.sector,?_,v.deficit⟩
  · intro i h
    exact v.lastEq _ _ h (v.toSlot _ (by omega)) (v.across i (by omega))
  · intro i h e
    have k := v.link i h
    rw [e] at k
    rw [k]; split <;> simp

theorem leafStart (h : FitsGrid S d) :
    ∃ π s g, SolidMap S d π ∧ 0≤s ∧ s<(S.P:Int) ∧
      Trace S d π s g ∧ Valid S.w s S.P g := by
  obtain ⟨π,solid,all⟩ := h
  obtain ⟨g,hg⟩ := all 0 (by decide) (by have := S.pos; omega)
  obtain ⟨i,l,one⟩ := hg.single
  obtain ⟨m,hm⟩ := all i (by omega) (by omega)
  refine ⟨π,i,m,solid,by omega,by omega,hm,hm.rooted ?_⟩
  intro j u eq
  unfold Paper.slot at eq
  rw [Int.ofNat_zero,Int.add_zero] at eq
  by_cases c : i+j<S.P
  · have k := one (i+j) c (by simp [Paper.slot,eq])
    omega
  · have k : (i:Int)+j=↑(i+j-S.P:Nat)+S.P := by omega
    rw [k,S.periodic] at eq
    have a := one (i+j-S.P) (by omega) (by simpa [Paper.slot] using eq)
    omega

end Nets.Grid
