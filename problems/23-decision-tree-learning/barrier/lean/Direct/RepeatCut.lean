import Barrier.Cube

/-!
# Opposite rows on a face of the Boolean cube

A face records the bits fixed so far. A surviving pair consists of two
separately compatible requirements. On the common coordinates it is
possible to switch from a positive completion to a negative one while
leaving every other bit unchanged.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Cut

abbrev DT (I : Type) := UniformBarrier.Tree I
abbrev Face (I : Type) := I → Option Bool

variable {I : Type} {P N C : Finset I} {F : Face I} {x : Input I}
  {t l h : DT I} {i : I} {b : Bool}

def Fits (F : Face I) (x : Input I) : Prop := ∀ i b, F i = some b → x i = b

def Live (F : Face I) (P N : Finset I) : Prop :=
  (∀ i ∈ P, F i ≠ some false) ∧ (∀ i ∈ N, F i ≠ some true)

/-- The only correctness assumption needed of a subtree. -/
def Separates (t : DT I) (F : Face I) (P N : Finset I) : Prop :=
  ∀ x, Fits F x →
    ((∀ j ∈ P, x j = true) → t.run x = true) ∧
    ((∀ j ∈ N, x j = false) → t.run x = false)

theorem live_free (a : Live F P N) (p : i ∈ P) (n : i ∈ N) : F i = none := by
  cases e : F i with
  | none => rfl
  | some b =>
    cases b
    · exact (a.1 i p e).elim
    · exact (a.2 i n e).elim

variable [DecidableEq I]

def pin (F : Face I) (i : I) (b : Bool) : Face I := Function.update F i (some b)

theorem fits_pin (free : F i = none) : Fits (pin F i b) x ↔ Fits F x ∧ x i = b := by
  constructor
  · intro a
    refine ⟨?_,a i b (by simp [pin])⟩
    intro j v hv
    have ne : j ≠ i := by rintro rfl; simp [free] at hv
    exact a j v (by simpa [pin,ne] using hv)
  · rintro ⟨a,e⟩ j v hv
    by_cases ne : j = i
    · subst j
      simpa [pin,← e] using hv
    exact a j v (by simpa [pin,ne] using hv)

theorem live_parent (free : F i = none) (a : Live (pin F i b) P N) : Live F P N := by
  constructor
  · intro j p eq
    have ne : j ≠ i := by rintro rfl; simp [free] at eq
    exact a.1 j p (by simpa [pin,ne] using eq)
  · intro j n eq
    have ne : j ≠ i := by rintro rfl; simp [free] at eq
    exact a.2 j n (by simpa [pin,ne] using eq)

theorem live_child_not_common (a : Live (pin F i b) P N) : i ∉ P ∩ N := by
  intro m
  obtain ⟨p,n⟩ := mem_inter.mp m
  simpa [pin] using live_free a p n

/-- For a pivotal pair this is the subcube with every requirement
except the pivot itself imposed. -/
def Scope (P N : Finset I) (x : Input I) : Prop :=
  (∀ j ∈ P \ N, x j = true) ∧ (∀ j ∈ N \ P, x j = false)

theorem scope_witness (a : Live F P N) : ∃ x, Fits F x ∧ Scope P N x := by
  refine ⟨fun j => (F j).getD (decide (j ∈ P)),?_,?_,?_⟩
  · intro j v hv
    simp [hv]
  · intro j hj
    obtain ⟨p,_⟩ := mem_sdiff.mp hj
    cases e : F j with
    | none => simp [e,p]
    | some v =>
      cases v
      · exact (a.1 j p e).elim
      · simp [e]
  · intro j hj
    obtain ⟨n,np⟩ := mem_sdiff.mp hj
    cases e : F j with
    | none => simp [e,np]
    | some v =>
      cases v
      · simp [e]
      · exact (a.2 j n e).elim

def fill (C : Finset I) (x : Input I) (b : Bool) : Input I :=
  fun j => if j ∈ C then b else x j

theorem switched (ok : Separates t F P N) (a : Live F P N)
    (fit : Fits F x) (s : Scope P N x) :
    t.run (fill (P ∩ N) x true) = true ∧ t.run (fill (P ∩ N) x false) = false := by
  have good (v : Bool) : Fits F (fill (P ∩ N) x v) := by
    intro j c e
    have outside : j ∉ P ∩ N := by
      intro m
      obtain ⟨p,n⟩ := mem_inter.mp m
      simp [live_free a p n] at e
    simpa [fill,outside] using fit j c e
  constructor
  · apply (ok _ (good true)).1
    intro j p
    by_cases n : j ∈ N
    · simp [fill,p,n]
    · simp [fill,n,s.1 j (mem_sdiff.mpr ⟨p,n⟩)]
  · apply (ok _ (good false)).2
    intro j n
    by_cases p : j ∈ P
    · simp [fill,p,n]
    · simp [fill,p,s.2 j (mem_sdiff.mpr ⟨n,p⟩)]

/-- The walk from every point in the indicated subcube must ask a
common bit. The two completions would otherwise follow that same walk. -/
theorem must_ask (ok : Separates t F P N) (a : Live F P N)
    (fit : Fits F x) (s : Scope P N x) : ∃ j ∈ P ∩ N, j ∈ t.tested x := by
  by_contra miss
  have same (v : Bool) : t.run (fill (P ∩ N) x v) = t.run x := by
    clear ok
    induction t with
    | leaf => rfl
    | ask j l h il ih =>
      have out : j ∉ P ∩ N := fun m => miss ⟨j,m,by simp [UniformBarrier.Tree.tested]⟩
      have e : fill (P ∩ N) x v j = x j := if_neg out
      rw [UniformBarrier.Tree.run, UniformBarrier.Tree.run, e]
      cases u : x j
      · exact il (fun ⟨k,m,w⟩ => miss ⟨k,m,by simp [UniformBarrier.Tree.tested,u,w]⟩)
      · exact ih (fun ⟨k,m,w⟩ => miss ⟨k,m,by simp [UniformBarrier.Tree.tested,u,w]⟩)
  obtain ⟨yes,no⟩ := switched ok a fit s
  rw [same] at yes no
  exact Bool.false_ne_true (no.symm.trans yes)

theorem terminal (ok : Separates (.leaf b) F P N) : ¬ Live F P N := by
  intro a
  obtain ⟨x,fit,s⟩ := scope_witness a
  obtain ⟨j,_,m⟩ := must_ask ok a fit s
  simp [UniformBarrier.Tree.tested] at m

end Direct.Repetition.Cut
