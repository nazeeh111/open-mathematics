import Frame

namespace ThreeRows.Frames
open Lift Transmission Shape

abbrev Row := List Cell

def reflectCell (x : Nat) := (2 - x/7)*7 + x%7

def Frame.mark (b : Frame) (s i x : Nat) : Cell :=
  ⟨s,i,if shape (b.part i s) == down then reflectCell x else x⟩

def Frame.single (b : Frame) (s i : Nat) : Row := guardWord.map (b.mark s i)

def Frame.weave (b : Frame) (s i j : Nat) : Row :=
  guardWord.flatMap fun x =>
    let y := b.mark s i x
    let z := b.mark s j x
    if x%2 == 0 then [y,z] else [z,y]

def Frame.singles (b : Frame) (s t : Nat) :=
  [b.single s 0,b.single t 0,b.single s 1,b.single t 1]

def adjacent (l : Row) := l.zip l.tail
def Frame.pair (b : Frame) (p : Pair) := (b.node p.1,b.node p.2)

def Frame.shows (b : Frame) (q : Test) (inputs outputs : List Row) :=
  b.sound q ∧ q.given.toList.map b.pair = inputs.flatMap adjacent ∧
    q.broken.toList.map (List.map b.pair) = outputs.map adjacent

instance (b q i o) : Decidable (Frame.shows b q i o) := by unfold Frame.shows; infer_instance

private def evalPair (g : Stack) (p : Cell × Cell) := (g p.1,g p.2)

private theorem eval_chain (g : Stack) (w : Row) :
    chain (w.map g) = (adjacent w).map (evalPair g) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases w with
    | nil => rfl
    | cons y t =>
      change (g x,g y) :: chain ((y :: t).map g) =
        (g x,g y) :: (adjacent (y :: t)).map (evalPair g)
      rw [ih]

private theorem eval_given (g : Stack) (l : List Row) :
    (l.map (List.map g)).flatMap chain = (l.flatMap adjacent).map (evalPair g) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.flatMap_cons,List.map_append,eval_chain,ih]

private theorem eval_broken (g : Stack) (l : List Row) :
    (l.map (List.map g)).map chain = (l.map adjacent).map (List.map (evalPair g)) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,eval_chain,ih]

variable {b : Frame} {q : Test} {x y : List Row} {f : Program}
  {k : Nat} {names : Nat → Nat} {w : Stack}

theorem Frame.shows.view (cert : b.shows q x y) (u : Sits b f k names) (ok : Valid f w) :
    View q (x.map (List.map (w ∘ shift k names))) (y.map (List.map (w ∘ shift k names))) := by
  obtain ⟨⟨nodes,edges⟩,given,broken⟩ := cert
  let r := w ∘ shift k names ∘ b.node
  refine ⟨r,?_,?_,?_,?_,?_⟩
  · intro i j hi hj ne eq
    obtain ⟨in_i,id_i⟩ := nodes i hi
    obtain ⟨in_j,id_j⟩ := nodes j hj
    have e := ok.strict _ _ (u.cell in_i) (u.cell in_j) eq
    have same := u.unique in_i in_j e
    exact ne (id_i.symm.trans ((congrArg b.decode same).trans id_j))
  · intro e he
    obtain ⟨a,c,valid⟩ := edges e he
    exact ok.directs _ _ _ (u.hinge a c valid)
  · intro e he g hg equal
    obtain ⟨a,c,first⟩ := edges e he
    obtain ⟨d,l,second⟩ := edges g hg
    have e₂ := u.hinge d l second
    rw [← equal] at e₂
    exact ok.pages _ _ _ _ _ (u.hinge a c first) e₂
  · rw [eval_given, ← given, List.map_map]
    rfl
  · rw [eval_broken, ← broken,List.map_map]
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply,List.map_map]
    rfl

def sensor (f : Program) (w : Stack) (s i : Nat) : Rank := fun a =>
  w ⟨s,i,if style f s == down then reflectCell a else a⟩

theorem Sits.sensor (u : Sits b f k names) (w : Stack)
    {s i} (hs : s < b.span) (hi : i < b.arms.length) :
    (w ∘ shift k names) ∘ b.mark s i = Frames.sensor f w (k+s) (names i) := by
  funext x
  simp only [Function.comp_apply,shift,Frame.mark,Frames.sensor,u.shape i hi s hs]

theorem Sits.single (u : Sits b f k names) (w : Stack) {s i}
    (hs : s < b.span) (hi : i < b.arms.length) :
    (b.single s i).map (w ∘ shift k names) =
      Transmission.single (Frames.sensor f w (k+s) (names i)) := by
  rw [Frame.single,List.map_map,u.sensor w hs hi]
  rfl

theorem Sits.weave (u : Sits b f k names) (w : Stack) {s i j}
    (hs : s < b.span) (hi : i < b.arms.length) (hj : j < b.arms.length) :
    (b.weave s i j).map (w ∘ shift k names) =
      Transmission.weave (Frames.sensor f w (k+s) (names i))
        (Frames.sensor f w (k+s) (names j)) := by
  rw [← u.sensor w hs hi, ← u.sensor w hs hj]
  rfl

end ThreeRows.Frames
