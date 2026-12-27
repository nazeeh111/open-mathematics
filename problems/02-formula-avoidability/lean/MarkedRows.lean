import Profile
import DescentInterface

/-!
An occurrence in a coded stage produces a simultaneous occurrence of a
decoded system in the previous stage. A row is the list of literal runs
separated by the live variables in one fragment. Marks may be different
on two copies of a literal. In contrast, the annotated interior of a
live variable must be the same in all fragments.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

inductive Row (α : Type) where
  | last (text : List α)
  | step (text : List α) (v : Variable) (tail : Row α)
  deriving Repr, DecidableEq

def Row.consText (s : List α) : Row α → Row α
  | .last t => .last (s ++ t)
  | .step t v rest => .step (s ++ t) v rest

def Row.eval (images : Variable → List α) : Row α → List α
  | .last t => t
  | .step t v rest => t ++ images v ++ rest.eval images

inductive Shape (β : Type) where
  | fixed (word : List β)
  | cut (left right : List β)
  deriving Repr, DecidableEq

def expand (layout : Variable → Shape β) : Pattern β → Row β
  | [] => .last []
  | .inr a :: rest => .consText [a] (expand layout rest)
  | .inl v :: rest =>
    match layout v with
    | .fixed u => .consText u (expand layout rest)
    | .cut l r => .step l v (.consText r (expand layout rest))

def Fits (m : Letter → List β) (cfg : Alphabet β) (images : Variable → List β)
    (layout : Variable → Shape β) (body : Variable → Tape β) : Prop :=
  ∀ v, match layout v with
  | .fixed u => u = images v
  | .cut l r => SplitImage m cfg (images v) l r (body v)

inductive Annotated (body : Variable → Tape β) : Row β → Tape β → Prop
  | last (t : Tape β) : Annotated body (.last (erase t)) t
  | step (t : Tape β) (v : Variable) {row : Row β} {tail : Tape β}
      (rest : Annotated body row tail) :
      Annotated body (.step (erase t) v row) (t ++ body v ++ tail)

variable {m : Letter → List β} {cfg : Alphabet β} {images : Variable → List β}
  {layout : Variable → Shape β} {body : Variable → Tape β}

theorem Annotated.prepend {row : Row β} {s : Tape β} (h : Annotated body row s)
    (t : Tape β) : Annotated body (row.consText (erase t)) (t ++ s) := by
  cases h with
  | last =>
    change Annotated body (.last (erase t ++ erase s)) (t ++ s)
    rw [← erase_append]
    exact Annotated.last _
  | step u v rest =>
    simpa [Row.consText, List.append_assoc] using Annotated.step (t ++ u) v rest

private theorem split_erase {s : Tape β} {l r : List β}
    (h : erase s = l ++ r) :
    ∃ p q, s = p ++ q ∧ erase p = l ∧ erase q = r := by
  exact ⟨s.take l.length, s.drop l.length, (List.take_append_drop _ _).symm,
    by rw [erase_take, h, List.take_left], by rw [erase_drop, h, List.drop_left]⟩

theorem Fits.annotate (valid : Fits m cfg images layout body)
    (p : Pattern β) {s : Tape β} (visible : Present m s)
    (he : erase s = instantiate images p) :
    Annotated body (expand layout p) s := by
  induction p generalizing s with
  | nil =>
    have h : s = [] := by simpa [erase, instantiate] using he
    subst s
    exact Annotated.last []
  | cons x p ih =>
    change erase s = x.elim images (fun a => [a]) ++ instantiate images p at he
    obtain ⟨u, t, rfl, hu, ht⟩ := split_erase he
    have marked := ih (visible.infix (List.suffix_append u t).isInfix) ht
    cases x with
    | inr a =>
      change erase u = [a] at hu
      simpa only [expand, hu] using marked.prepend u
    | inl v =>
      change erase u = images v at hu
      have interior := valid v
      cases eq : layout v with
      | fixed w =>
        rw [eq] at interior
        change w = images v at interior
        simpa only [expand, eq, interior, hu] using marked.prepend u
      | cut l r =>
        rw [eq] at interior
        change SplitImage m cfg (images v) l r (body v) at interior
        obtain ⟨pre, post, h, el, er⟩ :=
          interior.2.2.2.2 u (visible.infix (List.prefix_append u t).isInfix) hu
        simpa only [expand, eq, h, el, er, List.append_assoc]
          using Annotated.step pre v (marked.prepend post)

abbrev Edge (β : Type) := Option Variable → List β → Option Variable → List Letter → Prop

def flank (f : Variable → Tape β) : Option Variable → Tape β
  | none => []
  | some v => f v

def project (previous : Option Variable) (s : Tape β) : List Letter :=
  if previous.isSome then read s else parent s

/-- A gap records only the two adjacent marked portions, the literal
itself and its parent word. The gap may be empty. -/
def Seen (m : Letter → List β) (front back : Variable → Tape β) : Edge β :=
  fun previous text following output =>
  ∃ t, erase t = text ∧ Present m (flank back previous ++ t ++ flank front following) ∧
      project previous t = output

inductive Projects (edge : Edge β) : Option Variable → Row β → Row Letter → Prop
  | last {prev t out} (allowed : edge prev t none out) :
      Projects edge prev (.last t) (.last out)
  | step {prev t out v row child} (allowed : edge prev t (some v) out)
      (rest : Projects edge (some v) row child) :
      Projects edge prev (.step t v row) (.step out v child)

def decode (body : Variable → Tape β) (v : Variable) : List Letter := read (body v)

private theorem project_append {s : Tape β} (first : Begins s 0)
    (prev : Option Variable) (t rest : Tape β) :
    project prev (t ++ s ++ rest) = project prev t ++ read s ++ read rest := by
  cases prev with
  | some => simp [project]
  | none =>
    by_cases h : t = []
    · subst t
      cases s with
      | nil => simp [Begins] at first
      | cons a s =>
        have mark : a.first = true := by simpa [Begins] using first
        change parent ([] ++ (a :: s) ++ rest) = parent ([] : Tape β) ++ read (a :: s) ++ read rest
        simp [parent_of_first mark, parent, read, mark]
    · simp only [project, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [List.append_assoc, parent_append h, read_append, List.append_assoc]

variable {front back : Variable → Tape β}

theorem Annotated.projectRow {row : Row β} {s : Tape β} (marked : Annotated body row s)
    (first : ∀ v, Begins (body v) 0)
    (head : ∀ v, front v <+: body v)
    (foot : ∀ v, back v <:+ body v) (prev : Option Variable)
    (visible : Present m (flank back prev ++ s)) :
    ∃ child, Projects (Seen m front back) prev row child ∧
      child.eval (decode body) = project prev s := by
  induction marked generalizing prev with
  | last t =>
    exact ⟨.last (project prev t), .last ⟨t, rfl, by simpa [flank] using visible, rfl⟩, rfl⟩
  | @step t v row tail rest ih =>
    have gap : Present m (flank back prev ++ t ++ front v) := by
      apply visible.infix
      obtain ⟨q, h⟩ := head v
      exact ⟨[], q ++ tail, by rw [← h]; simp [List.append_assoc]⟩
    have more : Present m (flank back (some v) ++ tail) := by
      apply visible.infix
      obtain ⟨p, h⟩ := foot v
      exact ⟨flank back prev ++ t ++ p, [], by rw [← h]; simp [flank, List.append_assoc]⟩
    obtain ⟨child, derivation, value⟩ := ih (some v) more
    refine ⟨.step (project prev t) v child, .step ⟨t, rfl, gap, rfl⟩ derivation, ?_⟩
    rw [Row.eval, value, project_append (first v)]
    rfl

/-- Pull an actual realized fragment back to the preceding stage.
Sharing of the new assignment is explicit in the conclusion. -/
theorem project_occurrence (nonempty : ∀ x, m x ≠ []) (valid : Fits m cfg images layout body)
    (first : ∀ v, Begins (body v) 0)
    (head : ∀ v, front v <+: body v)
    (foot : ∀ v, back v <:+ body v)
    {n : Nat} {p : Pattern β} (occ : instantiate images p <:+: apply m (iterate n)) :
    ∃ child, Projects (Seen m front back) none (expand layout p) child ∧
      child.eval (decode body) <:+: iterate n := by
  rw [← erase_encode] at occ
  obtain ⟨s, inside, he⟩ := lift_infix occ
  have present : Present m s := ⟨n, inside⟩
  have marked := valid.annotate p present he
  obtain ⟨child, proj, value⟩ :=
    marked.projectRow first head foot none (m := m) (by simpa [flank] using present)
  exact ⟨child, proj, by rw [value]; exact parent_infix nonempty inside⟩

#print axioms project_occurrence

end FormulaAvoidability.B5.Marked
