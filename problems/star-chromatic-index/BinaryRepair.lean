import Lean

namespace BinaryRepair

variable {E C : Type}

/-- Fixed colors and the two repair colors belong to disjoint palettes. -/
def paint (fixed : E → Option C) (label : E → Bool) (e : E) : C ⊕ Bool :=
  match fixed e with
  | some c => .inl c
  | none => .inr (label e)

def Free (fixed : E → Option C) (a : E) : Prop := fixed a = none

def EqualFixed (fixed : E → Option C) (a b : E) : Prop :=
  ∃ c, fixed a = some c ∧ fixed b = some c

def StaticChecks (incident : E → E → Prop) (window : E → E → E → E → Prop)
    (fixed : E → Option C) : Prop :=
  (∀ a b, incident a b → ¬ EqualFixed fixed a b) ∧
  (∀ a b c d, window a b c d →
    ¬ (EqualFixed fixed a c ∧ EqualFixed fixed b d)) ∧
  (∀ a b c d, window a b c d →
    ¬ (Free fixed a ∧ Free fixed b ∧ Free fixed c ∧ Free fixed d))

/-- The generators of the conflict graph. Inequality is symmetric, so
    the generators can be used in either orientation. -/
inductive Conflict (incident : E → E → Prop) (window : E → E → E → E → Prop)
    (fixed : E → Option C) : E → E → Prop where
  | incident {a b} : incident a b → Free fixed a → Free fixed b →
      Conflict incident window fixed a b
  | first {a b c d} : window a b c d → Free fixed a → Free fixed c →
      EqualFixed fixed b d → Conflict incident window fixed a c
  | second {a b c d} : window a b c d → Free fixed b → Free fixed d →
      EqualFixed fixed a c → Conflict incident window fixed b d

def Valid (incident : E → E → Prop) (window : E → E → E → E → Prop)
    (color : E → C ⊕ Bool) : Prop :=
  (∀ a b, incident a b → color a ≠ color b) ∧
  (∀ a b c d, window a b c d → ¬ (color a = color c ∧ color b = color d))

private theorem equalPaint (fixed : E → Option C) (label : E → Bool) (a b : E) :
    paint fixed label a = paint fixed label b ↔
      EqualFixed fixed a b ∨ (Free fixed a ∧ Free fixed b ∧ label a = label b) := by
  cases ha : fixed a <;> cases hb : fixed b <;>
    simp [paint, EqualFixed, Free, ha, hb, eq_comm]

private theorem boolAlternates (a b c d : Bool) (hab : a ≠ b) (hbc : b ≠ c)
    (hcd : c ≠ d) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- A two-color repair is valid exactly when the static checks pass and
    its labels properly color the free-edge conflict graph. -/
theorem valid_iff (incident : E → E → Prop) (window : E → E → E → E → Prop)
    (successive : ∀ a b c d, window a b c d →
      incident a b ∧ incident b c ∧ incident c d)
    (fixed : E → Option C) (label : E → Bool) :
    Valid incident window (paint fixed label) ↔
      StaticChecks incident window fixed ∧
      (∀ a b, Conflict incident window fixed a b → label a ≠ label b) := by
  constructor
  · rintro ⟨proper, nonalternating⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b inc eq
      exact proper a b inc ((equalPaint fixed label a b).mpr (Or.inl eq))
    · rintro a b c d w ⟨ac, bd⟩
      exact nonalternating a b c d w
        ⟨(equalPaint fixed label a c).mpr (Or.inl ac),
         (equalPaint fixed label b d).mpr (Or.inl bd)⟩
    · rintro a b c d w ⟨fa, fb, fc, fd⟩
      obtain ⟨ab, bc, cd⟩ := successive a b c d w
      have diff : ∀ x y, incident x y → Free fixed x → Free fixed y →
          label x ≠ label y := fun x y inc fx fy eq =>
        proper x y inc ((equalPaint fixed label x y).mpr (Or.inr ⟨fx, fy, eq⟩))
      obtain ⟨ac, bd⟩ := boolAlternates (label a) (label b) (label c) (label d)
        (diff a b ab fa fb) (diff b c bc fb fc) (diff c d cd fc fd)
      exact nonalternating a b c d w
        ⟨(equalPaint fixed label a c).mpr (Or.inr ⟨fa, fc, ac⟩),
         (equalPaint fixed label b d).mpr (Or.inr ⟨fb, fd, bd⟩)⟩
    · intro a b conflict eq
      cases conflict with
      | incident inc fa fb =>
        exact proper _ _ inc ((equalPaint fixed label _ _).mpr (Or.inr ⟨fa, fb, eq⟩))
      | first w fa fc bd =>
        exact nonalternating _ _ _ _ w
          ⟨(equalPaint fixed label _ _).mpr (Or.inr ⟨fa, fc, eq⟩),
           (equalPaint fixed label _ _).mpr (Or.inl bd)⟩
      | second w fb fd ac =>
        exact nonalternating _ _ _ _ w
          ⟨(equalPaint fixed label _ _).mpr (Or.inl ac),
           (equalPaint fixed label _ _).mpr (Or.inr ⟨fb, fd, eq⟩)⟩
  · rintro ⟨⟨fixedProper, fixedNonalternating, noFreeWindow⟩, labelsProper⟩
    constructor
    · intro a b inc eq
      rcases (equalPaint fixed label a b).mp eq with eqFixed | ⟨fa, fb, eqLabel⟩
      · exact fixedProper a b inc eqFixed
      · exact labelsProper a b (.incident inc fa fb) eqLabel
    · rintro a b c d w ⟨ac, bd⟩
      rcases (equalPaint fixed label a c).mp ac with acFixed | ⟨fa, fc, acLabel⟩
      · rcases (equalPaint fixed label b d).mp bd with bdFixed | ⟨fb, fd, bdLabel⟩
        · exact fixedNonalternating a b c d w ⟨acFixed, bdFixed⟩
        · exact labelsProper b d (.second w fb fd acFixed) bdLabel
      · rcases (equalPaint fixed label b d).mp bd with bdFixed | ⟨fb, fd, _⟩
        · exact labelsProper a c (.first w fa fc bdFixed) acLabel
        · exact noFreeWindow a b c d w ⟨fa, fb, fc, fd⟩

#print axioms valid_iff

end BinaryRepair
