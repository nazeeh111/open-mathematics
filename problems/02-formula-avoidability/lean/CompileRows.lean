import Carrier

/-!
Compile the portion between two successive live variables into literal
pieces and slots. Filling in the slots must reproduce a placement for
every realized marked seam.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

abbrev Slot := Variable × Bool
abbrev Values := Slot → Event
abbrev Part := Piece ⊕ Slot
abbrev Vars := Variable → Bool

def atom (R : Values) : Part → Piece
  | .inl u => u
  | .inr v => (R v).part

def run (B : Board β) (R : Values) : List Part → Piece
  | [] => B.blank
  | a :: u => (atom R a).cat (run B R u)

def colorAt (R : Values) (back : Bool) : Option Variable → Option Letter :=
  Option.map (fun v => (R (v,back)).color)

def edgeOf (B : Board β) (m : Letter → List β) (R : Values) : Edge Part :=
  fun a p b z =>
    Genuine B m (colorAt R true a) (colorAt R false b) (run B R p) z

def compile (B : Board β) (live : Vars) : Pattern β → Row Part
  | [] => .last []
  | .inr x :: p => .consText [.inl (B.digit x)] (compile B live p)
  | .inl v :: p =>
    if live v then .step [.inr (v,false)] v (.consText [.inr (v,true)] (compile B live p))
    else .consText [.inr (v,false)] (compile B live p)

inductive Encodes (B : Board β) (m : Letter → List β) (R : Values) :
    Option Variable → Row β → Row Part → Prop
  | last {i : Option Variable} {w u}
      (fit : ∀ t, erase t = w → Binds B (run B R u) (capBlock m (colorAt R true i) ++ t)) :
      Encodes B m R i (.last w) (.last u)
  | step {i : Option Variable} {w u v r q}
      (fit : ∀ t, erase t = w → Binds B (run B R u)
        (capBlock m (colorAt R true i) ++ t ++ block m (R (v,false)).color))
      (rest : Encodes B m R (some v) r q) :
      Encodes B m R i (.step w v r) (.step u v q)

variable {m : Letter → List β} {B : Board β} {R : Values}
  {i : Option Variable} {r : Row β} {q : Row Part}

private theorem cut_front {s : Tape β} {l t : List β}
    (h : erase s = l ++ t) : ∃ p u, s = p ++ u ∧ erase p = l ∧ erase u = t :=
  ⟨s.take l.length, s.drop l.length, (List.take_append_drop _ _).symm,
    by rw [erase_take,h,List.take_left], by rw [erase_drop,h,List.drop_left]⟩

theorem Encodes.prepend (c : Encodes B m R none r q) (s : List β) (a : Part)
    (bind : ∀ t, erase t = s →
      Binds B (atom R a) (capBlock m (colorAt R true i) ++ t)) :
    Encodes B m R i (r.consText s) (q.consText [a]) := by
  cases c with
  | last fit =>
    apply Encodes.last
    intro t ht
    obtain ⟨p,u,rfl,hp,hu⟩ := cut_front ht
    simpa only [colorAt, Option.map_none, capBlock, Option.elim_none, List.nil_append,
      List.append_assoc, List.singleton_append, run] using (bind p hp).cat (fit u hu)
  | step fit rest =>
    refine Encodes.step ?_ rest
    intro t ht
    obtain ⟨p,u,rfl,hp,hu⟩ := cut_front ht
    simpa only [colorAt, Option.map_none, capBlock, Option.elim_none, List.nil_append,
      List.append_assoc, List.singleton_append, run] using (bind p hp).cat (fit u hu)

private theorem text_binds (B : Board β) {t : Tape β} {s : List β}
    (h : erase t = s) : Binds B (B.text s) t := by
  rw [← h]
  exact Binds.text _ _

def fill (B : Board β) (m : Letter → List β) (c : Variable → Carrier β) : Values :=
  fun v => (c v.1).event B m v.2

theorem fill_head (B : Board β) (m : Letter → List β) (c : Variable → Carrier β)
    (v : Variable) : (fill B m c (v,false)).color = (c v).head := by
  simp only [fill, Carrier.event]
  cases (c v).shape <;> rfl

theorem fill_foot (B : Board β) (m : Letter → List β) (c : Variable → Carrier β)
    (v : Variable) : (fill B m c (v,true)).color = (c v).foot := by
  simp only [fill, Carrier.event]
  cases (c v).shape <;> rfl

theorem compile_encodes (nz : ∀ x, m x ≠ []) (B : Board β)
    (c : Variable → Carrier β) (p : Pattern β) :
    Encodes B m (fill B m c) none (expand (fun v => (c v).shape) p)
      (compile B (fun v => (c v).live) p) := by
  induction p with
  | nil =>
    apply Encodes.last
    intro t h
    have e : t = [] := by simpa [erase] using h
    subst t
    exact Binds.blank B
  | cons x p ih =>
    cases x with
    | inr x =>
      apply Encodes.prepend ih
      intro t h
      have hh := text_binds B h
      cases t with
      | nil => simp [erase] at h
      | cons a t =>
        simp [erase] at h
        rw [h.2, ← h.1]
        exact Binds.digit B a
    | inl v =>
      cases eq : (c v).shape with
      | fixed u =>
        simp only [expand, compile, Carrier.live, eq, Bool.false_eq_true, ↓reduceIte]
        apply Encodes.prepend ih
        intro t h
        change Binds B ((c v).event B m false).part t
        simp only [Carrier.event, eq]
        exact text_binds B h
      | cut l r =>
        simp only [expand, compile, Carrier.live, eq, ↓reduceIte]
        apply Encodes.step
        · intro t h
          rw [fill_head]
          change Binds B (((c v).event B m false).part.cat B.blank)
            ([] ++ t ++ block m (c v).head)
          have a := ((text_binds B h).cat (Binds.anchor B nz (c v).head)).cat (Binds.blank B)
          simpa only [Carrier.event, eq, Bool.false_eq_true, ↓reduceIte, List.append_nil,
            List.nil_append] using a
        · apply Encodes.prepend ih
          intro t h
          change Binds B ((c v).event B m true).part
            (block m (fill B m c (v,true)).color ++ t)
          rw [fill_foot]
          simp only [Carrier.event, eq, ↓reduceIte]
          exact (Binds.anchor B nz _).cat (text_binds B h)

def before (m : Letter → List β) (R : Values) (v : Variable) :=
  block m (R (v,false)).color

def after (m : Letter → List β) (R : Values) (v : Variable) :=
  block m (R (v,true)).color

private theorem left_flank (m : Letter → List β) (R : Values) (i) :
    flank (after m R) i = capBlock m (colorAt R true i) := by cases i <;> rfl

private theorem trace_at (R : Values) (i : Option Variable) (t : Tape β) :
    trace (colorAt R true i).isSome t = project i t := by cases i <;> rfl

theorem Encodes.project {z : Row Letter} (coded : Encodes B m R i r q)
    (act : Projects (Seen m (before m R) (after m R)) i r z) :
    Projects (edgeOf B m R) i q z := by
  induction coded generalizing z with
  | last fit =>
    cases act with
    | last good =>
      obtain ⟨t,h,inside,he⟩ := good
      rw [left_flank] at inside
      apply Projects.last
      refine ⟨t,inside,?_,(trace_at _ _ _).trans he⟩
      change Binds _ _ (_ ++ [])
      rw [List.append_nil]
      exact fit t h
  | step fit _ ih =>
    cases act with
    | step good rest =>
      obtain ⟨t,h,inside,he⟩ := good
      rw [left_flank] at inside
      exact .step ⟨t,inside,fit t h,(trace_at _ _ _).trans he⟩ (ih rest)

#print axioms compile_encodes
#print axioms Encodes.project

end FormulaAvoidability.B5.Marked
