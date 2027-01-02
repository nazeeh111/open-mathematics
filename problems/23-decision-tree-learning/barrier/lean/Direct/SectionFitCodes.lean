import Direct.SectionFitQueries

/-!
# Face lists and binary decoders

The learner first collects one batch of membership values. The finite
optimization then uses only its transcript. Neither the comparison tree
nor its exceptional set is supplied to the learner.
-/

open Finset UniformBarrier
namespace Direct.Section.Fit
open Direct.Fit Repetition.Cut Repetition.Prune

variable {I : Type} [Fintype I] {n s d B : ℕ} {σ δ : ℚ}
    {L : List (Face I)} {W : Fin n → Input I} {E : Finset (Input I)}

section
variable [LinearOrder I]

def fit (L : List (Face I)) (W : Fin n → Input I) (data : List (Input I × Bool))
    (d s : ℕ) : DT I :=
  Opt.solve (allow (faces L)) (cost W data) d s

def learn (L : List (Face I)) (W : Fin n → Input I) (d s : ℕ) (f : Input I → Bool) :
    DT I := fit L W (answers (questions L W) f) d s

/-- Sharp form with the actual truncated mass and the number of distinct faces. -/
theorem learn_spec (reg : Regular W σ) (t : DT I) (fr : Fresh t blank)
    (size : t.leaves ≤ s) (cover : Covers (faces L) E blank t d) :
    let o := learn L W d s t.run
    let data := answers (questions L W) t.run
    Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ s ∧
    ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤
      (E.card : ℚ) / Fintype.card (Input I) + unresolved t d / 2 + s * σ ∧
    (questions L W).length ≤ (faces L).card * n ∧
    entries (faces L) (cost W data) d s ≤ (faces L).card * s := by
  have est := estimates reg L t size
  obtain ⟨fresh, dep, cap, err⟩ := est.solve (root_mem L) t fr (fun _ => rfl) size cover
  rw [dist_card, allowance, missed_blank] at err
  exact ⟨fresh, dep, cap, err, questions_bound L W, entries_bound (root_mem L) _ d s⟩

/-- A list of at most `m` distinct faces including the empty one. -/
theorem learn_bound {m : ℕ} (reg : Regular W σ) (t : DT I) (fr : Fresh t blank)
    (size : t.leaves ≤ s) (cover : Covers (faces L) E blank t d)
    (small : (E.card : ℚ) / Fintype.card (Input I) ≤ δ) (few : (faces L).card ≤ m) :
    let o := learn L W d s t.run
    let data := answers (questions L W) t.run
    Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ s ∧
    ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤
      δ + (s : ℚ) / 2^d / 4 + s * σ ∧
    (questions L W).length ≤ m * n ∧
    entries (faces L) (cost W data) d s ≤ m * s := by
  obtain ⟨fresh, dep, cap, err, queries, cells⟩ := learn_spec reg t fr size cover
  have le := allowance_bound size small d
  rw [allowance, missed_blank] at le
  exact ⟨fresh, dep, cap, err.trans (add_le_add le le_rfl),
    queries.trans (Nat.mul_le_mul_right n few), cells.trans (Nat.mul_le_mul_right s few)⟩

end

/-- Enumerate all binary descriptions up to the given budget. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | b+1 => [] :: ((words b).map (false :: ·) ++ (words b).map (true :: ·))

theorem words_length (B : ℕ) : (words B).length + 1 = 2^(B+1) := by
  induction B with
  | zero => rfl
  | succ b ih =>
    rw [words, List.length_cons, List.length_append, List.length_map, List.length_map,
      pow_succ _ (b+1)]
    omega

theorem mem_words {w : List Bool} (h : w.length ≤ B) : w ∈ words B := by
  induction B generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h), words]
    exact List.mem_cons_self
  | succ b ih =>
    rw [words]
    cases w with
    | nil => exact List.mem_cons_self
    | cons a w =>
      have old := ih (Nat.le_of_succ_le_succ h)
      apply List.mem_cons_of_mem
      rw [List.mem_append]
      cases a
      · exact Or.inl (List.mem_map.mpr ⟨w, old, rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨w, old, rfl⟩)

theorem short_of_mem_words {w : List Bool} (h : w ∈ words B) : w.length ≤ B := by
  induction B generalizing w with
  | zero =>
    rw [words, List.mem_singleton] at h
    rw [h]
    exact le_rfl
  | succ b ih =>
    rw [words, List.mem_cons, List.mem_append] at h
    rcases h with rfl | low | high
    · exact Nat.zero_le _
    · obtain ⟨v, mem, rfl⟩ := List.mem_map.mp low
      exact Nat.succ_le_succ (ih mem)
    · obtain ⟨v, mem, rfl⟩ := List.mem_map.mp high
      exact Nat.succ_le_succ (ih mem)

/-- An invalid word may decode to the empty face. -/
def decoded (read : List Bool → Face I) (B : ℕ) : List (Face I) := (words B).map read

omit [Fintype I] in
/-- No value of the decoder beyond the budget affects the search. -/
theorem decoded_congr {read other : List Bool → Face I}
    (same : ∀ w : List Bool, w.length ≤ B → read w = other w) :
    decoded read B = decoded other B :=
  List.map_congr_left (fun w h => same w (short_of_mem_words h))

theorem decoded_bound (read : List Bool → Face I) (B : ℕ) :
    (faces (decoded read B)).card ≤ 2^(B+1) := by
  apply (faces_le _).trans
  rw [decoded, List.length_map, words_length]

theorem decoded_cover [DecidableEq I] {read : List Bool → Face I} {t : DT I}
    (paths : ∀ p G i, Vertex blank t p G i → p.length < d →
      ∀ x, x ∉ E → Fits G x → ∃ w : List Bool, w.length ≤ B ∧ read w = pin G i (x i)) :
    Covers (faces (decoded read B)) E blank t d := by
  intro p G i v short x good fits
  obtain ⟨w, len, eq⟩ := paths p G i v short x good fits
  exact mem_faces.mpr (.inr (List.mem_map.mpr ⟨w, mem_words len, eq⟩))

end Direct.Section.Fit
