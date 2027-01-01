import Direct.FitCodeBase

/-!
# Counting faces by phase codes

On the common set, record the answer and phase at each pinned coordinate.
Elsewhere, record those two fields together with an index in the list
available at the start of the phase. The outside records occupy at most
`r` slots. Empty slots take a separate symbol.

Two faces with the same code agree at the start of every phase by
induction. This makes their indices refer to the same coordinates,
even when the lists depend on earlier answers.
-/

open Finset
open scoped Classical
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

variable {I : Type} {q m r : ℕ}

/-- List the labels of a small set in fixed space, with no spurious labels.
This also handles a zero budget or an empty alphabet. -/
private theorem pack {A : Type} (S : Finset I) (le : S.card ≤ r) (label : S → A) :
    ∃ slots : Fin r → Option A, ∀ a, (∃ t, slots t = some a) ↔ ∃ i, label i = a := by
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin r) by simpa using le)
  let slots (t : Fin r) :=
    if h : ∃ i, idx i = t then some (label h.choose) else none
  refine ⟨slots, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht⟩
    unfold slots at ht
    split at ht
    · exact ⟨_, Option.some.inj ht⟩
    · contradiction
  · rintro ⟨i, rfl⟩
    have h : ∃ j, idx j = idx i := ⟨i, rfl⟩
    refine ⟨idx i, ?_⟩
    unfold slots
    rw [dif_pos h, idx.injective h.choose_spec]

private abbrev PhaseCode (B : Finset I) (q m r : ℕ) :=
  (B → Option (Bool × Fin q)) × (Fin r → Option ((Bool × Fin q) × Fin m))

variable [DecidableEq I] {B : Finset I}

/-- Interpret one phase using the list reconstructed from its starting face. -/
private def reads (name : Face I → Fin m → Option I) (c : PhaseCode B q m r)
    (G : Face I) (i : I) (b : Bool) (h : Fin q) : Prop :=
  if hi : i ∈ B then c.1 ⟨i, hi⟩ = some (b, h)
  else ∃ t j, c.2 t = some ((b, h), j) ∧ name G j = some i

private def records (name : Face I → Fin m → Option I) (c : PhaseCode B q m r)
    (F : Face I) (tag : I → Fin q) : Prop :=
  ∀ i b h, reads name c (before F tag h) i b h ↔ F i = some b ∧ tag i = h

omit [DecidableEq I] in
private theorem before_some (F : Face I) (tag : I → Fin q) (h : Fin q) (i : I) (b : Bool) :
    before F tag h i = some b ↔ ∃ k, k < h ∧ F i = some b ∧ tag i = k := by
  by_cases lt : tag i < h <;> simp [before, lt]

/-- Agreement up to each phase makes the next list identical. -/
private theorem unique_face {name : Face I → Fin m → Option I} {c : PhaseCode B q m r}
    {F G : Face I} {tagF tagG : I → Fin q}
    (hf : records name c F tagF) (hg : records name c G tagG) : F = G := by
  have same (h : Fin q) : ∀ i b,
      (F i = some b ∧ tagF i = h) ↔ (G i = some b ∧ tagG i = h) := by
    induction h using WellFoundedLT.induction with
    | ind h ih =>
      have start : before F tagF h = before G tagG h := by
        funext i
        apply Option.ext
        intro b
        change before F tagF h i = some b ↔ before G tagG h i = some b
        rw [before_some, before_some]
        exact exists_congr fun k => and_congr_right fun lt => ih k lt i b
      intro i b
      rw [← hf, ← hg, start]
  funext i
  apply Option.ext
  intro b
  exact ⟨fun e => ((same (tagF i) i b).mp ⟨e, rfl⟩).1,
    fun e => ((same (tagG i) i b).mpr ⟨e, rfl⟩).1⟩

variable [Fintype I]

private theorem encode_face (F : Face I) (tag : I → Fin q)
    (name : Face I → Fin m → Option I)
    (listed : ∀ i ∈ pins F \ B, ∃ j, name (before F tag (tag i)) j = some i)
    (few : (pins F \ B).card ≤ r) :
    ∃ c : PhaseCode B q m r, records name c F tag := by
  let S := pins F \ B
  obtain ⟨index, hindex⟩ := Classical.axiomOfChoice (fun i : S => listed i i.property)
  let label (i : S) := (((F i).getD false, tag i), index i)
  obtain ⟨slots, used⟩ := pack S few label
  let inside (i : B) := (F i).map fun b => (b, tag i)
  refine ⟨(inside, slots), ?_⟩
  intro i b h
  by_cases hi : i ∈ B
  · cases e : F i <;> simp [reads, hi, inside, e]
  simp only [reads, dif_neg hi]
  constructor
  · rintro ⟨t, j, ht, hj⟩
    obtain ⟨a, ha⟩ := (used ((b, h), j)).mp ⟨t, ht⟩
    have pin : F a ≠ none := (mem_filter.mp (mem_sdiff.mp a.property).1).2
    obtain ⟨v, hv⟩ : ∃ v, F a = some v := by
      cases eq : F a with
      | none => contradiction
      | some v => exact ⟨v, rfl⟩
    simp only [label, hv, Option.getD_some, Prod.mk.injEq] at ha
    obtain ⟨⟨rfl, phase⟩, rank⟩ := ha
    have ha' := hindex a
    rw [phase, rank, hj] at ha'
    rw [Option.some.inj ha']
    exact ⟨hv, phase⟩
  · rintro ⟨eq, rfl⟩
    have mem : i ∈ S := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [eq]⟩, hi⟩
    let a : S := ⟨i, mem⟩
    have ha : label a = ((b, tag i), index a) := by simp [label, a, eq]
    obtain ⟨t, ht⟩ := (used _).mpr ⟨a, ha⟩
    exact ⟨t, index a, ht, hindex a⟩

/-- Count faces whose outside pins come from the lists available at the
start of their phases. Each face may choose its own tag assignment. -/
theorem phase_card_le (U : Finset (Face I)) (B : Finset I)
    (tag : Face I → I → Fin q) (choices : Face I → Finset I)
    (size : ∀ G, (choices G).card ≤ m)
    (listed : ∀ F ∈ U, ∀ i ∈ pins F, i ∉ B → i ∈ choices (before F (tag F) (tag F i)))
    (few : ∀ F ∈ U, (pins F \ B).card ≤ r) :
    U.card ≤ (1 + 2*q)^B.card * (1 + 2*q*m)^r := by
  obtain ⟨name, names⟩ := Classical.axiomOfChoice
    (fun G => pack (choices G) (size G) Subtype.val)
  have enc (F : U) : ∃ c : PhaseCode B q m r, records name c F (tag F) := by
    refine encode_face F (tag F) name ?_ (few F F.property)
    intro i hi
    obtain ⟨pin, out⟩ := mem_sdiff.mp hi
    exact (names _ i).mpr ⟨⟨i, listed F F.property i pin out⟩, rfl⟩
  obtain ⟨code, valid⟩ := Classical.axiomOfChoice enc
  have inj : Function.Injective code := by
    intro F G eq
    have hf := valid F
    rw [eq] at hf
    exact Subtype.ext (unique_face hf (valid G))
  simpa only [PhaseCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_coe, Fintype.card_bool, Fintype.card_fin, Nat.add_comm _ 1] using
    Fintype.card_le_of_injective code inj

end Direct.Fit
