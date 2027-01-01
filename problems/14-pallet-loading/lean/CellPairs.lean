import Mathlib.Data.Nat.GCD.Basic

/-!
The variables are the comparisons of unlike contacts on the four sides.
A missing pair of values forbids their conjunction. One omitted key gives
a unit clause, and two omitted keys allow rejection without variables.
-/
namespace PalletLoading.Cells

abbrev Assignment (ι : Type*) := ι → Bool
abbrev Test (ι : Type*) := Assignment ι → Prop

variable {ι : Type*}

/-- A constant placeholder permits zero or one variable in a pair. -/
def lookup (z : Assignment ι) (i : Option ι) : Bool :=
  match i with
  | none => false
  | some j => z j

/-- A candidate has support on every pair of variables. -/
def Hull (R : Test ι) (z : Assignment ι) : Prop :=
  ∀ i j, ∃ w, R w ∧ lookup w i = lookup z i ∧ lookup w j = lookup z j

/-- The test is recovered exactly by forbidding missing pairs. -/
def Binary (R : Test ι) : Prop := ∀ z, Hull R z → R z

structure Ban (ι : Type*) where
  left : Option ι
  right : Option ι
  first : Bool
  second : Bool

/-- The clause (left ≠ first) ∨ (right ≠ second). -/
def Ban.holds (b : Ban ι) (z : Assignment ι) : Prop :=
  lookup z b.left ≠ b.first ∨ lookup z b.right ≠ b.second

def Missing (R : Test ι) (b : Ban ι) : Prop := ∀ w, R w → b.holds w

theorem hull_iff {R : Test ι} {z : Assignment ι} :
    Hull R z ↔ ∀ b, Missing R b → b.holds z := by
  constructor
  · intro h b hm
    obtain ⟨w, hw, he, hf⟩ := h b.left b.right
    simpa only [Ban.holds, he, hf] using hm w hw
  · intro h i j
    by_contra hn
    have miss : Missing R ⟨i,j,lookup z i,lookup z j⟩ := by
      intro w hw
      by_cases e : lookup w i = lookup z i
      · exact .inr (fun f => hn ⟨w, hw, e, f⟩)
      · exact .inl e
    exact (h _ miss).elim (fun e => e rfl) (fun e => e rfl)

theorem Binary.cnf {R : Test ι} (h : Binary R) (z : Assignment ι) :
    R z ↔ ∀ b, Missing R b → b.holds z := by
  exact ⟨fun hz _ hb => hb _ hz, fun hz => h _ (hull_iff.mpr hz)⟩

theorem binary_iff {R : Test ι} :
    Binary R ↔ ∃ F : Ban ι → Prop, ∀ z, R z ↔ ∀ b, F b → b.holds z := by
  refine ⟨fun h => ⟨Missing R, h.cnf⟩, ?_⟩
  rintro ⟨F,h⟩ z hz
  exact (h z).mpr (fun b hb => hull_iff.mp hz b (fun w hw => (h w).mp hw b hb))

variable {R S : Test ι} {z : Assignment ι}

theorem Hull.weaken (h : Hull R z) (imp : ∀ w, R w → S w) : Hull S z := by
  intro i j
  obtain ⟨w,hw,hi,hj⟩ := h i j
  exact ⟨w,imp w hw,hi,hj⟩

theorem Binary.and (h : Binary R) (g : Binary S) :
    Binary (fun v => R v ∧ S v) := by
  exact fun _ hz => ⟨h _ (hz.weaken fun _ t => t.1), g _ (hz.weaken fun _ t => t.2)⟩

theorem Binary.all {α : Type*} {F : α → Test ι} (h : ∀ i, Binary (F i)) :
    Binary (fun z => ∀ i, F i z) :=
  fun _ hz i => h i _ (hz.weaken fun _ t => t i)

/-- A side supplies a constant choice or a signed comparison.
The second argument of 'choice' says which bit means true. -/
inductive Lit (ι : Type*) where
  | fixed : Bool → Lit ι
  | choice : ι → Bool → Lit ι

def Lit.key : Lit ι → Option ι
  | .fixed _ => none
  | .choice i _ => some i

def Lit.eval (l : Lit ι) (z : Assignment ι) : Bool :=
  match l with
  | .fixed b => b
  | .choice i b => z i == b

theorem Lit.same {l : Lit ι} {w : Assignment ι}
    (h : lookup w l.key = lookup z l.key) : l.eval w = l.eval z := by
  cases l with
  | fixed => rfl
  | choice i b =>
    change w i = z i at h
    simp only [Lit.eval,h]

theorem Lit.fixed_eq {l : Lit ι} (h : l.key = none) (w z : Assignment ι) :
    l.eval w = l.eval z := by
  apply Lit.same
  rw [h]
  rfl

theorem Hull.match_pair (h : Hull R z) (l r : Lit ι) :
    ∃ w, R w ∧ l.eval w = l.eval z ∧ r.eval w = r.eval z := by
  obtain ⟨w,hw,e,f⟩ := h l.key r.key
  exact ⟨w,hw,Lit.same e,Lit.same f⟩

/-- An arbitrary predicate of two signed comparisons is a binary test. -/
theorem binary_of_pair (l r : Lit ι) (f : Bool → Bool → Prop) :
    Binary (fun z => f (l.eval z) (r.eval z)) := by
  intro z h
  obtain ⟨w,hw,he,hf⟩ := h.match_pair l r
  change f (l.eval w) (r.eval w) at hw
  rw [he,hf] at hw
  exact hw

end PalletLoading.Cells
