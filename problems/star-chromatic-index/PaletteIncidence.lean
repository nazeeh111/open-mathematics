import Lean

namespace PaletteIncidence

variable {V E C : Type}

/-- Distinct edge IDs may have the same two endpoints. -/
def Arc (ends : E → V × V) (e : E) (u v : V) : Prop :=
  ends e = (u, v) ∨ ends e = (v, u)

def Loopless (ends : E → V × V) : Prop :=
  ∀ e, (ends e).1 ≠ (ends e).2

def Proper (ends : E → V × V) (color : E → C) : Prop :=
  ∀ ⦃i j x y z⦄, Arc ends i x y → Arc ends j x z → i ≠ j → color i ≠ color j

def Sees (ends : E → V × V) (color : E → C) (v : V) (c : C) : Prop :=
  ∃ e w, Arc ends e v w ∧ color e = c

/-- A corner with two different outer vertices must miss at least one
of its two opposite colors at those outer vertices. -/
def PaletteCondition (ends : E → V × V) (color : E → C) : Prop :=
  ∀ ⦃j k u v w⦄, Arc ends j u v → Arc ends k v w → u ≠ w →
    Sees ends color u (color k) → Sees ends color w (color j) → False

/-- All vertices of a four-edge window are distinct, except that its
last vertex may equal the first (giving a four-cycle). -/
def Window (x u v w y : V) : Prop :=
  x ≠ u ∧ x ≠ v ∧ x ≠ w ∧ u ≠ v ∧ u ≠ w ∧ u ≠ y ∧
    v ≠ w ∧ v ≠ y ∧ w ≠ y

def NoAlternation (ends : E → V × V) (color : E → C) : Prop :=
  ∀ ⦃i j k l x u v w y⦄, Arc ends i x u → Arc ends j u v →
    Arc ends k v w → Arc ends l w y → Window x u v w y →
    color i = color k → color j = color l → False

private theorem arc_rev {ends : E → V × V} {i u v}
    (h : Arc ends i u v) : Arc ends i v u := h.elim Or.inr Or.inl

private theorem distinct_ends {ends : E → V × V} {i u v}
    (h : Loopless ends) (e : Arc ends i u v) : u ≠ v := by
  cases e with
  | inl e => simpa [e] using h i
  | inr e => exact Ne.symm (by simpa [e] using h i)

private theorem other_end {ends : E → V × V} {color : E → C} {i j x u v}
    (hp : Proper ends color) (a : Arc ends i x u) (b : Arc ends j x v)
    (h : color i = color j) : u = v := by
  by_cases eq : i = j
  · subst j
    rcases a with a | a <;> rcases b with b | b <;>
      have q := a.symm.trans b <;> simp_all
  · exact False.elim (hp a b eq h)

/-- The two witnesses in the opposite palettes extend the corner to an
actual simple four-edge path or a four-cycle, even with parallel edges. -/
theorem extend_corner {ends : E → V × V} {color : E → C}
    (hl : Loopless ends) (hp : Proper ends color) {j k u v w}
    (hj : Arc ends j u v) (hk : Arc ends k v w) (huw : u ≠ w)
    (hu : Sees ends color u (color k)) (hw : Sees ends color w (color j)) :
    ∃ i l x y, Arc ends i x u ∧ Arc ends l w y ∧
      Window x u v w y ∧ color i = color k ∧ color j = color l := by
  obtain ⟨i,x,hi,hik⟩ := hu
  obtain ⟨l,y,he,hlj⟩ := hw
  have huv := distinct_ends hl hj
  have hvw := distinct_ends hl hk
  refine ⟨i,l,x,y,arc_rev hi,he,?_,hik,hlj.symm⟩
  refine ⟨(distinct_ends hl hi).symm, ?_, ?_, huv, huw, ?_, hvw, ?_, distinct_ends hl he⟩
  · rintro rfl
    exact huw (other_end hp (arc_rev hi) hk hik)
  · rintro rfl
    exact huv (other_end hp (arc_rev hi) (arc_rev hk) hik)
  · rintro rfl
    exact hvw (other_end hp hj (arc_rev he) hlj.symm)
  · rintro rfl
    exact huw (other_end hp (arc_rev hj) (arc_rev he) hlj.symm)

theorem palette_iff_no_alternation {ends : E → V × V} {color : E → C}
    (hl : Loopless ends) (hp : Proper ends color) :
    PaletteCondition ends color ↔ NoAlternation ends color := by
  constructor
  · intro hc i j k l x u v w y hi hj hk he hw hik hjl
    exact hc hj hk hw.2.2.2.2.1 ⟨i,x,arc_rev hi,hik⟩ ⟨l,y,he,hjl.symm⟩
  · intro hs j k u v w hj hk huw hu hw
    obtain ⟨i,l,x,y,hi,he,win,hik,hjl⟩ := extend_corner hl hp hj hk huw hu hw
    exact hs hi hj hk he win hik hjl

#print axioms palette_iff_no_alternation

end PaletteIncidence
