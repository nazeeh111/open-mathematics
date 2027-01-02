import Direct.SectionFitCertificate

/-!
# An optional cache for increasing targets

A hit needs no query. Each miss appends one previously absent certificate
and uses one label plus one label per coordinate. The log lists requests
by discovery, with newer blocks first. The bound holds for any sequence,
including requests used for discovering faces before the fit.
-/

open Finset UniformBarrier
namespace Direct.Section.Fit.Cache
open Repetition.Cut

structure Store (I : Type) where
  rows : List (Input I × Bool)
  calls : List (Input I)

variable {I : Type} [Fintype I] {K : Store I} {x : Input I} {f : Input I → Bool}

structure Valid (f : Input I → Bool) (K : Store I) : Prop where
  minimal : ∀ r ∈ K.rows, Minimal f r
  distinct : K.rows.Nodup
  count : K.calls.length = (Fintype.card I + 1) * K.rows.length

def known (K : Store I) (x : Input I) : Bool :=
  K.rows.any fun r => decide (Extends r.2 r.1 x)

def value (K : Store I) (x : Input I) : Bool :=
  K.rows.any fun r => r.2 && decide (Extends r.2 r.1 x)

theorem known_iff :
    known K x = true ↔ ∃ r ∈ K.rows, Extends r.2 r.1 x := by
  simp only [known, List.any_eq_true, decide_eq_true_eq]

theorem Valid.correct (ok : Valid f K) (up : Monotone f) (hit : known K x = true) :
    value K x = f x := by
  apply (show ∀ a b : Bool, (a = true ↔ b = true) → a = b by decide)
  simp only [value, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, mem, pos, h⟩
    exact (h.label up (ok.minimal r mem).1).trans pos
  intro pos
  obtain ⟨r, mem, h⟩ := known_iff.mp hit
  exact ⟨r, mem, (h.label up (ok.minimal r mem).1).symm.trans pos, h⟩

theorem Valid.limit (t : DT I) (ok : Valid t.run K) :
    K.calls.length ≤ (Fintype.card I + 1) * t.leaves := by
  rw [ok.count, ← List.toFinset_card_of_nodup ok.distinct]
  apply Nat.mul_le_mul_left
  exact minimal_bound t _ (fun r h => ok.minimal r (List.mem_toFinset.mp h))
    (fun _ _ _ _ _ _ => rfl)

variable [LinearOrder I]

/-- Update after one request. Each new certificate keeps a copy of its
label, so reading cached values never evaluates f. -/
def issue (f : Input I → Bool) (K : Store I) (x : Input I) : Store I :=
  if known K x then K else
  let b := f x
  let out := shrink f b (univ.sort (· ≤ ·)) x
  ⟨(out.1, b) :: K.rows, (x :: out.2) ++ K.calls⟩

theorem Valid.issue_spec (ok : Valid f K) (up : Monotone f) (x : Input I) :
    Valid f (issue f K x) ∧ known (issue f K x) x = true ∧
      ∀ y, known K y = true → known (issue f K x) y = true := by
  by_cases hit : known K x = true
  · rw [issue, if_pos hit]
    exact ⟨ok, hit, fun _ h => h⟩
  let coords : List I := univ.sort (· ≤ ·)
  let out := shrink f (f x) coords x
  let r := (out.1, f x)
  obtain ⟨label, sub, len, small⟩ := shrink_spec up (show f x = f x from rfl) coords
  have good : Minimal f r := by
    refine ⟨label, ?_⟩
    intro y fy h
    funext j
    exact small y fy h j (by simp [coords, mem_sort])
  have new : r ∉ K.rows := fun h => hit (known_iff.mpr ⟨r, h, sub⟩)
  rw [issue, if_neg hit]
  refine ⟨⟨?_, List.nodup_cons.mpr ⟨new, ok.distinct⟩, ?_⟩,
    known_iff.mpr ⟨r, List.mem_cons_self, sub⟩, ?_⟩
  · intro p mem
    rcases List.mem_cons.mp mem with eq | old
    · exact eq.symm ▸ good
    exact ok.minimal p old
  · change ((x :: out.2) ++ K.calls).length =
      (Fintype.card I + 1) * (r :: K.rows).length
    have size : out.2.length = Fintype.card I :=
      len.trans (by rw [show coords = univ.sort (· ≤ ·) from rfl, length_sort, card_univ])
    rw [List.length_append, List.length_cons, List.length_cons, size, ok.count, Nat.mul_succ,
      Nat.add_comm]
  · intro y old
    obtain ⟨p, mem, h⟩ := known_iff.mp old
    exact known_iff.mpr ⟨p, List.mem_cons_of_mem _ mem, h⟩

/-- Process the list from right to left. -/
def prepare (f : Input I → Bool) : List (Input I) → Store I
  | [] => ⟨[], []⟩
  | x :: xs => issue f (prepare f xs) x

theorem prepare_spec (up : Monotone f) (qs : List (Input I)) :
    Valid f (prepare f qs) ∧ ∀ x ∈ qs, known (prepare f qs) x = true := by
  induction qs with
  | nil => exact ⟨⟨by simp [prepare], by simp [prepare], by simp [prepare]⟩, by simp⟩
  | cons x xs ih =>
    obtain ⟨ok, hit, keep⟩ := ih.1.issue_spec up x
    refine ⟨ok, ?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact hit
    exact keep y (ih.2 y old)

theorem issue_congr (g : Input I → Bool)
    (agree : ∀ y ∈ (issue f K x).calls, f y = g y) :
    issue f K x = issue g K x := by
  rw [issue, issue]
  by_cases hit : known K x = true
  · rw [if_pos hit, if_pos hit]
  rw [issue, if_neg hit] at agree
  have first := agree x (List.mem_append_left _ List.mem_cons_self)
  have rest := shrink_congr (f := f) (x := x) (b := f x) g (univ.sort (· ≤ ·))
    (fun _ mem => agree _ (List.mem_append_left _ (List.mem_cons_of_mem _ mem)))
  rw [if_neg hit, if_neg hit]
  dsimp only
  rw [rest, first]

/-- The entire final store is determined by the actual logged answers. -/
theorem prepare_congr (g : Input I → Bool) (qs : List (Input I))
    (agree : ∀ y ∈ (prepare f qs).calls, f y = g y) : prepare f qs = prepare g qs := by
  induction qs with
  | nil => rfl
  | cons x xs ih =>
    have old : ∀ y ∈ (prepare f xs).calls, f y = g y := by
      intro y mem
      apply agree
      rw [prepare, issue]
      split
      · exact mem
      exact List.mem_append_right _ mem
    rw [prepare, prepare, ← ih old]
    exact issue_congr g agree

end Direct.Section.Fit.Cache
