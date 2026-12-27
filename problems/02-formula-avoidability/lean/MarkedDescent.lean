import FactorCover

/-!
A marked occurrence remembers its actual parent blocks.  We read one
parent at each block start and also read the initial partial block, if any.
This defines the parent of a whole fragment and makes its decomposition at
the marked cuts exact, even when the fragment begins or ends inside a block.
-/

namespace FormulaAvoidability.B5.Marked

abbrev Letter := Fin 5

structure Atom (β : Type) where
  value : β
  parent : Letter
  first : Bool
  last : Bool
  deriving DecidableEq, Repr

abbrev Tape (β : Type) := List (Atom β)

def annotate (x : Letter) (first : Bool) : List β → Tape β
  | [] => []
  | a :: s => ⟨a, x, first, s.isEmpty⟩ :: annotate x false s

def block (m : Letter → List β) (x : Letter) : Tape β :=
  annotate x true (m x)

def encode (m : Letter → List β) (s : List Letter) : Tape β :=
  s.flatMap (block m)

def erase (s : Tape β) : List β := s.map Atom.value

def read (s : Tape β) : List Letter :=
  s.filterMap fun a => if a.first then some a.parent else none

def parent : Tape β → List Letter
  | [] => []
  | x :: s => x.parent :: read s

@[simp] theorem erase_append (s t : Tape β) :
    erase (s ++ t) = erase s ++ erase t := List.map_append

@[simp] theorem read_append (s t : Tape β) :
    read (s ++ t) = read s ++ read t := List.filterMap_append

@[simp] theorem encode_append (m : Letter → List β) (s t : List Letter) :
    encode m (s ++ t) = encode m s ++ encode m t := by simp [encode]

@[simp] theorem length_erase (s : Tape β) : (erase s).length = s.length := by simp [erase]

@[simp] theorem erase_annotate (x : Letter) (flag : Bool) (s : List β) :
    erase (annotate x flag s) = s := by
  induction s generalizing flag with
  | nil => rfl
  | cons a s ih =>
    change a :: erase (annotate x false s) = a :: s
    rw [ih]

@[simp] theorem erase_encode (m : Letter → List β) (s : List Letter) :
    erase (encode m s) = apply m s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change erase (annotate x true (m x) ++ encode m s) = m x ++ apply m s
    simp only [erase_append, erase_annotate, ih]

@[simp] theorem read_interior (x : Letter) (s : List β) :
    read (annotate x false s) = [] := by
  induction s with
  | nil => rfl
  | cons a s ih => exact ih

theorem read_block (m : Letter → List β) (x : Letter) (hne : m x ≠ []) :
    read (block m x) = [x] := by
  unfold block
  cases h : m x with
  | nil => exact (hne h).elim
  | cons a s =>
    change x :: read (annotate x false s) = [x]
    rw [read_interior]

theorem read_encode {m : Letter → List β} (hne : ∀ x, m x ≠ []) (s : List Letter) :
    read (encode m s) = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change read (block m x ++ encode m s) = x :: s
    rw [read_append, read_block _ _ (hne x), ih]
    rfl

theorem parent_append {s : Tape β} (hne : s ≠ []) (t : Tape β) :
    parent (s ++ t) = parent s ++ read t := by
  cases s with
  | nil => exact (hne rfl).elim
  | cons a s => simp [parent]

theorem parent_of_first {a : Atom β} {s : Tape β} (first : a.first = true) :
    parent (a :: s) = read (a :: s) := by simp [parent, read, first]

private theorem suffix_block {x : Letter} {s : List β} {frag : Tape β} (flag : Bool)
    (hs : frag <:+ annotate x flag s) (hne : frag ≠ []) : parent frag = [x] := by
  induction s generalizing flag with
  | nil =>
    have hlen := hs.length_le
    simp [annotate] at hlen
    exact (hne hlen).elim
  | cons a s ih =>
    rw [annotate] at hs
    rcases List.suffix_cons_iff.mp hs with h | h
    · rw [h]
      simp [parent]
    · exact ih false h

theorem parent_suffix {m : Letter → List β} (hne : ∀ x, m x ≠ [])
    {s : List Letter} {frag : Tape β} (h : frag <:+ encode m s) :
    parent frag <:+ s := by
  induction s generalizing frag with
  | nil =>
    have hlen := h.length_le
    simp [encode] at hlen
    simp [hlen, parent]
  | cons x s ih =>
    obtain ⟨p, hp⟩ := h
    change p ++ frag = block m x ++ encode m s at hp
    rcases List.append_eq_append_iff.mp hp with ⟨r, h1, h2⟩ | ⟨r, _, h2⟩
    · by_cases hr : r = []
      · rw [hr, List.nil_append] at h2
        exact (ih (by rw [h2]; exact List.suffix_rfl)).trans (List.suffix_cons x s)
      · have hs : r <:+ annotate x true (m x) := ⟨p, h1.symm⟩
        rw [h2, parent_append hr, suffix_block true hs hr, read_encode hne]
        exact List.suffix_refl _
    · exact (ih ⟨r, h2.symm⟩).trans (List.suffix_cons x s)

theorem parent_infix {m : Letter → List β} (hne : ∀ x, m x ≠ [])
    {s : List Letter} {frag : Tape β} (h : frag <:+: encode m s) :
    parent frag <:+: s := by
  obtain ⟨p, q, hpq⟩ := h
  have hs : frag ++ q <:+ encode m s := ⟨p, by simpa [List.append_assoc] using hpq⟩
  have hp : parent frag <+: parent (frag ++ q) := by
    by_cases he : frag = []
    · simp [he, parent]
    · exact ⟨read q, (parent_append he _).symm⟩
  exact hp.isInfix.trans (parent_suffix hne hs).isInfix

/-- Pull an arbitrary occurrence back to its true marked positions. -/
theorem lift_infix {frag : List β} {tape : Tape β} (h : frag <:+: erase tape) :
    ∃ marked : Tape β, marked <:+: tape ∧ erase marked = frag := by
  obtain ⟨p, q, h⟩ := h
  let l := tape.take p.length
  let rest := tape.drop p.length
  let w := rest.take frag.length
  let r := rest.drop frag.length
  have split : l ++ w ++ r = tape := by
    simp only [l, rest, w, r, List.append_assoc, List.take_append_drop]
  have hmap : erase rest = frag ++ q := by
    change List.map Atom.value (List.drop p.length tape) = _
    rw [List.map_drop]
    change List.drop p.length (erase tape) = _
    rw [← h, List.append_assoc, List.drop_left]
  refine ⟨w, ⟨l, r, split⟩, ?_⟩
  change List.map Atom.value (List.take frag.length rest) = _
  rw [List.map_take]
  change List.take frag.length (erase rest) = _
  rw [hmap, List.take_left]

/-- A shared decoded word is always nonempty when the chosen interior
begins at a block start. -/
theorem read_ne_nil {a : Atom β} (h : a.first = true) (s : Tape β) :
    read (a :: s) ≠ [] := by rw [← parent_of_first h]; simp [parent]

#print axioms parent_infix
#print axioms lift_infix

end FormulaAvoidability.B5.Marked
