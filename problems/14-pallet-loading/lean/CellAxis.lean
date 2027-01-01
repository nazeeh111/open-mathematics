import CellPairs

/-!
An axis reads the two side choices at a probe. Each endpoint indicator
uses one choice. Each threshold bit can use both. The checked conditions
are the count identity, absent and dummy slots, and pins from every
candidate of a variable comparison on the perpendicular axis.
-/
namespace PalletLoading.Cells
variable {ι : Type*}

structure Axis (ι : Type*) where
  side : Bool → Lit ι
  available : Bool → Bool → Bool
  threshold : Bool → Bool → Bool → Bool
  dummy : Bool → Bool
  present : Bool → Bool

namespace Axis

def pick (a : Axis ι) (s : Bool) (z : Assignment ι) : Bool :=
  (a.side s).eval z

def flag (a : Axis ι) (s : Bool) (z : Assignment ι) : Bool :=
  a.available s (a.pick s z)

def value (a : Axis ι) (z : Assignment ι) (s : Bool) : ℕ :=
  (a.flag s z).toNat

def slot (a : Axis ι) (t : Bool) (z : Assignment ι) : Bool :=
  a.threshold t (a.pick false z) (a.pick true z)

def charge (a : Axis ι) : ℕ := (a.dummy false).toNat + (a.dummy true).toNat

/-- t is the candidate orientation even when that candidate loses
the comparison. s is false at the near end, true at the far end. -/
structure Valid (a b : Axis ι) (z : Assignment ι) : Prop where
  count : (a.slot false z).toNat + (a.slot true z).toNat + a.charge =
    a.value z false + a.value z true
  extra : ∀ t, a.dummy t = true → a.slot t z = false
  absent : ∀ t, a.present t = false → a.slot t z = false
  pin : ∀ s, (b.side s).key ≠ none → ∀ t, b.available s t = false →
    a.slot t z = (s && a.present t)

def Same (a : Axis ι) (w z : Assignment ι) := ∀ s, a.pick s w = a.pick s z

variable {a b : Axis ι} {w z : Assignment ι} {R : Test ι}

theorem Same.slot_eq (h : a.Same w z) (t : Bool) : a.slot t w = a.slot t z := by
  simp only [slot,h false,h true]

theorem Same.value_eq (h : a.Same w z) (s : Bool) : a.value w s = a.value z s := by
  simp only [value,flag,h s]

theorem pair_match (a : Axis ι) (h : Hull R z) : ∃ w, R w ∧ a.Same w z := by
  obtain ⟨w,hw,e,f⟩ := h.match_pair (a.side false) (a.side true)
  exact ⟨w,hw,fun s => by cases s; exact e; exact f⟩

theorem Valid.exchange (hw : a.Valid b w) (h : a.Same w z) : a.Valid b z where
  count := by
    simpa only [h.slot_eq,h.value_eq] using hw.count
  extra t ht := (h.slot_eq t).symm.trans (hw.extra t ht)
  absent t ht := (h.slot_eq t).symm.trans (hw.absent t ht)
  pin s hs t ht := (h.slot_eq t).symm.trans (hw.pin s hs t ht)

theorem binary_valid (a b : Axis ι) : Binary (a.Valid b) := by
  intro z h
  obtain ⟨_,hw,e⟩ := pair_match a h
  exact hw.exchange e

def Fixed (a b : Axis ι) (t : Bool) : Prop :=
  ∀ w z, a.Valid b w → a.Valid b z → a.slot t w = a.slot t z

def BothVary (a b : Axis ι) : Prop := ∀ t, ¬ a.Fixed b t

theorem BothVary.on (h : a.BothVary b) {s : Bool} (hs : (b.side s).key ≠ none)
    (t : Bool) : b.available s t = true := by
  cases ht : b.available s t with
  | true => rfl
  | false =>
    exact False.elim (h t fun _ _ p q => (p.pin s hs t ht).trans (q.pin s hs t ht).symm)

theorem BothVary.constant (h : a.BothVary b) (w z : Assignment ι) (s : Bool) :
    b.value w s = b.value z s := by
  by_cases hs : (b.side s).key = none
  · simp only [value,flag,pick,Lit.fixed_eq hs w z]
  · simp only [value,flag,h.on hs]

theorem BothVary.zero (h : a.BothVary b) : a.charge = 0 := by
  have hd : ∀ t, a.dummy t = false := by
    intro t
    cases ht : a.dummy t with
    | false => rfl
    | true =>
      exact False.elim (h t fun _ _ p q => (p.extra t ht).trans (q.extra t ht).symm)
  simp [charge,hd]

/-- The perpendicular slot sum is fixed. One fixed slot fixes both. -/
theorem BothVary.fixed (h : a.BothVary b) {t : Bool} (ht : b.Fixed a t)
    (u : Bool) : b.Fixed a u := by
  intro w z hw hz
  have e := congrArg Bool.toNat (ht w z hw hz)
  have f := hw.count
  rw [h.constant w z false,h.constant w z true] at f
  have g := hz.count
  have same : (b.slot u w).toNat = (b.slot u z).toNat := by
    cases t <;> cases u <;> omega
  cases i : b.slot u w <;> cases j : b.slot u z <;> simp_all

/-- When both axes vary in both slots, at least one comparison on
each axis is a constant. -/
theorem BothVary.wall (h : a.BothVary b) (g : b.BothVary a) :
    ∃ s, (a.side s).key = none := by
  by_contra hn
  have hs : ∀ s, (a.side s).key ≠ none := fun s e => hn ⟨s,e⟩
  have allTrue (z : Assignment ι) (hz : a.Valid b z) : a.slot false z = true := by
    have e := hz.count
    simp only [h.zero,value,flag,g.on (hs false),g.on (hs true),Bool.toNat_true] at e
    cases i : a.slot false z <;> cases j : a.slot true z <;> simp_all
  exact h false fun _ _ p q => (allTrue _ p).trans (allTrue _ q).symm

theorem same_of_one_fixed {s : Bool} (hs : (a.side s).key = none)
    (e : (a.side (!s)).eval w = (a.side (!s)).eval z) : a.Same w z := by
  intro t
  by_cases h : t = s
  · subst t
    exact Lit.fixed_eq hs _ _
  · have : t = !s := by cases t <;> cases s <;> simp_all
    rw [this]
    exact e

end Axis
end PalletLoading.Cells
