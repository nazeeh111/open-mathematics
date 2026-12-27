import Guard

/-!
Finite domains for descriptor slots. A fixed short variable contributes
one slot. A variable carried to the previous stage contributes one left
and one right slot with boundary colors of its new image. Positions of
two different slots of one variable need not be disjoint.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

structure Event where
  color : Letter
  part : Piece
  deriving Repr, DecidableEq

structure Domain where
  frozen : List Event
  first : List Event
  last : List Event

structure Carrier (β : Type) where
  shape : Shape β
  body : Tape β
  head : Letter
  foot : Letter

def Carrier.live (c : Carrier β) : Bool :=
  match c.shape with
  | .fixed _ => false
  | .cut .. => true

def Carrier.event (c : Carrier β) (B : Board β) (m : Letter → List β) (back : Bool) : Event :=
  match c.shape with
  | .fixed u => ⟨if back then c.foot else c.head, if back then B.blank else B.text u⟩
  | .cut l r =>
    if back then ⟨c.foot,(B.anchor m c.foot).cat (B.text r)⟩
    else ⟨c.head,(B.text l).cat (B.anchor m c.head)⟩

def Carrier.fixed (m : Letter → List β) (u : List β) : Carrier β :=
  ⟨.fixed u,block m 0,0,0⟩

structure Carrier.FitsOne (c : Carrier β) (m : Letter → List β) (cfg : Alphabet β)
    (image : List β) : Prop where
  fit : match c.shape with
    | .fixed u => u = image
    | .cut l r => SplitImage m cfg image l r c.body
  first : Begins c.body 0
  front : block m c.head <+: c.body
  back : block m c.foot <:+ c.body
  head : [c.head] <+: read c.body
  foot : [c.foot] <:+ read c.body

variable {m : Letter → List β} {cfg : Alphabet β} {B : Board β}
    {image l r : List β} {k : Nat} {g : Guard β} {t : Tape β}

theorem erase_block (m : Letter → List β) (x : Letter) : erase (block m x) = m x :=
  erase_annotate x true _

theorem Carrier.fixed_ok (nz : ∀ x, m x ≠ []) (cfg : Alphabet β) (image : List β) :
    (Carrier.fixed m image).FitsOne m cfg image := by
  have z : Begins (block m 0) 0 := by
    obtain ⟨x,u,e⟩ := List.exists_cons_of_ne_nil (nz 0)
    rw [block, e]
    rfl
  have e := read_block m 0 (nz 0)
  exact ⟨rfl,z,List.prefix_rfl,List.suffix_refl _,by simp [Carrier.fixed,e],
    by simp [Carrier.fixed,e]⟩

private theorem left_token {i : Letter}
    (nz : ∀ x, m x ≠ []) (B : Board β)
    (split : SplitImage m cfg image l r t) (anchor : block m i <+: t) :
    Shows B m image (l ++ m i) true false ((B.text l).cat (B.anchor m i)) := by
  refine ⟨by simp [nz i], ?_⟩
  intro s hp he
  obtain ⟨p,q,h,hp,hq⟩ := split.2.2.2.2 _ hp he
  obtain ⟨u,hu⟩ := anchor
  refine ⟨[], p ++ block m i, u ++ q, ?_, ?_, ?_, fun _ => rfl, by simp⟩
  · rw [h, ← hu]
    simp [List.append_assoc]
  · rw [erase_append, hp, erase_block]
  · rw [← hp]
    exact (Binds.text B p).cat (Binds.anchor B nz i)

private theorem right_token {j : Letter}
    (nz : ∀ x, m x ≠ []) (B : Board β)
    (split : SplitImage m cfg image l r t) (anchor : block m j <:+ t) :
    Shows B m image (m j ++ r) false true ((B.anchor m j).cat (B.text r)) := by
  refine ⟨by simp [nz j], ?_⟩
  intro s hp he
  obtain ⟨p,q,h,hp,hq⟩ := split.2.2.2.2 _ hp he
  obtain ⟨u,hu⟩ := anchor
  refine ⟨p ++ u, block m j ++ q, [], ?_, ?_, ?_, by simp, fun _ => rfl⟩
  · rw [h, ← hu]
    simp [List.append_assoc]
  · rw [erase_append, hq, erase_block]
  · rw [← hq]
    exact (Binds.anchor B nz j).cat (Binds.text B q)

def Domain.admits (D : Domain) (c : Carrier β) (B : Board β) (m : Letter → List β) : Prop :=
  if c.live then c.event B m false ∈ D.first ∧ c.event B m true ∈ D.last
  else c.event B m false ∈ D.frozen ∧ c.event B m true = ⟨0,B.blank⟩

def Synchronizes (m : Letter → List β) (cfg : Alphabet β) : Prop :=
  ∀ {s : Tape β}, Present m s → s ≠ [] → erase s ∈ cfg.small ∨
    ∃ left right body, SplitImage m cfg (erase s) left right body

variable [DecidableEq β]

def domains (m : Letter → List β) (cfg : Alphabet β) (B : Board β)
    (k : Nat) (g : Guard β) : Domain where
  frozen := cfg.small.filterMap (fun u =>
    let p := B.text u
    if allowed B k g true true u p then some ⟨0,p⟩ else none)
  first := (List.finRange 5).flatMap (fun i =>
    cfg.starts.filterMap (fun u =>
      let p := (B.text u).cat (B.anchor m i)
      if allowed B k g true false (u ++ m i) p then some ⟨i,p⟩ else none))
  last := (List.finRange 5).flatMap (fun j =>
    cfg.ends.filterMap (fun u =>
      let p := (B.anchor m j).cat (B.text u)
      if allowed B k g false true (m j ++ u) p then some ⟨j,p⟩ else none))

/-- The argument does not require the two fragment occurrences to be
disjoint or aligned with one another. -/
theorem select_carrier (nz : ∀ x, m x ≠ []) (sync : Synchronizes m cfg)
    (cap : Contains m k B) {n : Nat} (holds : g.Holds (apply m (iterate n)) image)
    (hne : image ≠ []) (seen : Suitable m image) :
    ∃ c, c.FitsOne m cfg image ∧ (domains m cfg B k g).admits c B m := by
  obtain ⟨s,hs,rfl⟩ := seen
  have visible : Suitable m (erase s) := ⟨s, hs, rfl⟩
  have hns : s ≠ [] := by intro h; simp [h, erase] at hne
  rcases sync hs hns with small | ⟨left,right,body,split⟩
  · refine ⟨Carrier.fixed m _, Carrier.fixed_ok nz _ _, ?_⟩
    have ok := (Shows.of_fixed B m hne).allowed cap holds visible
    constructor
    · apply List.mem_filterMap.mpr
      exact ⟨_,small,by simp only [ok, ↓reduceIte]; rfl⟩
    · rfl
  obtain ⟨p,q,eq,_,_⟩ := split.2.2.2.2 s hs rfl
  have hb : Present m body := hs.infix ⟨p,q,eq.symm⟩
  obtain ⟨i,j,hi,hj,pi,pj⟩ := hb.wholeBlocks nz split.2.2.1 split.2.2.2.1
  refine ⟨⟨.cut left right,body,i,j⟩,⟨split,split.2.2.1,hi,hj,pi,pj⟩,?_⟩
  constructor
  · have ok := (left_token nz B split hi).allowed cap holds visible
    refine List.mem_flatMap.mpr ⟨i, (show ∀ x, x ∈ List.finRange 5 by decide) i,?_⟩
    refine List.mem_filterMap.mpr ⟨left,split.1,?_⟩
    simp only [ok, ↓reduceIte]
    rfl
  · have ok := (right_token nz B split hj).allowed cap holds visible
    refine List.mem_flatMap.mpr ⟨j, (show ∀ x, x ∈ List.finRange 5 by decide) j,?_⟩
    refine List.mem_filterMap.mpr ⟨right,split.2.1,?_⟩
    simp only [ok, ↓reduceIte]
    rfl

#print axioms select_carrier

end FormulaAvoidability.B5.Marked
