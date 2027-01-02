import Direct.SectionFitCodes
import Mathlib.Data.List.Sublists

/-!
# Recovering the required paths from descriptions of terminal faces

Descriptions need not reveal the order of the tests. For each decoded
face with at most d assigned bits, try deleting arbitrary subsets of
its pins. At most 2^d faces per description suffice.
-/

open Finset UniformBarrier
namespace Direct.Section.Fit
open Direct.Fit Repetition.Cut Repetition.Prune

variable {I : Type} {F G : Face I} {t : DT I} {p : List Bool} {i : I}
    {d B : ℕ} {x : Input I}

section
variable [DecidableEq I]

/-- Last face on the path after at most d answers, including early leaves. -/
def terminal : Face I → DT I → ℕ → Input I → Face I
  | A, .leaf _, _, _ => A
  | A, .ask _ _ _, 0, _ => A
  | A, .ask j l r, k+1, y =>
      if y j then terminal (pin A j true) r k y else terminal (pin A j false) l k y

theorem terminal_under (fr : Fresh t F) (d : ℕ) (x : Input I) :
    Under F (terminal F t d x) := by
  induction t generalizing F d with
  | leaf => exact .refl _
  | ask j l r il ir =>
    cases d with
    | zero => exact .refl _
    | succ k =>
      rw [Fresh] at fr
      rw [terminal]
      split
      · exact ((Under.refl _).drop fr.1 true).trans (ir fr.2.2 k)
      · exact ((Under.refl _).drop fr.1 false).trans (il fr.2.1 k)

theorem vertex_terminal (v : Vertex F t p G i) (fr : Fresh t F)
    (short : p.length < d) (fits : Fits G x) :
    Under (pin G i (x i)) (terminal F t d x) := by
  induction v generalizing d with
  | @root A j l r =>
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ short)
    | succ k =>
      rw [Fresh] at fr
      cases e : x j
      · rw [terminal, if_neg (by simp [e])]
        exact terminal_under fr.2.1 k x
      · rw [terminal, if_pos e]
        exact terminal_under fr.2.2 k x
  | @left A j l r q H h v ih =>
    rw [Fresh] at fr
    have pinFit := (v.extends_face fr.2.1).1.fits fits
    have bit := ((fits_pin fr.1).mp pinFit).2
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ short)
    | succ k =>
      rw [terminal, if_neg (by simp [bit])]
      exact ih fr.2.1 (Nat.lt_of_succ_lt_succ short) fits
  | @right A j l r q H h v ih =>
    rw [Fresh] at fr
    have pinFit := (v.extends_face fr.2.2).1.fits fits
    have bit := ((fits_pin fr.1).mp pinFit).2
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ short)
    | succ k =>
      rw [terminal, if_pos bit]
      exact ih fr.2.2 (Nat.lt_of_succ_lt_succ short) fits

theorem terminal_width [Fintype I] (fr : Fresh t F) (d : ℕ) (x : Input I) :
    width (terminal F t d x) ≤ width F + d := by
  induction t generalizing F d with
  | leaf => exact Nat.le_add_right _ _
  | ask j l r il ir =>
    cases d with
    | zero => exact le_rfl
    | succ k =>
      rw [Fresh] at fr
      rw [terminal]
      split
      · apply (ir fr.2.2 k).trans
        rw [width_pin fr.1]
        omega
      · apply (il fr.2.1 k).trans
        rw [width_pin fr.1]
        omega

end

variable [Fintype I] [LinearOrder I]

def retain (G : Face I) (S : List I) : Face I :=
  fun j => if j ∈ S then G j else none

/-- Ignore overly wide faces before expanding. -/
def subsets (d : ℕ) (G : Face I) : List (Face I) :=
  if width G ≤ d then ((pins G).sort (· ≤ ·)).sublists.map (retain G) else []

theorem subsets_length (d : ℕ) (G : Face I) : (subsets d G).length ≤ 2^d := by
  rw [subsets]
  split
  · rename_i le
    rw [List.length_map, List.length_sublists, length_sort]
    exact Nat.pow_le_pow_right (by decide) le
  exact Nat.zero_le _

theorem mem_subsets (u : Under F G) (le : width G ≤ d) : F ∈ subsets d G := by
  let coords := (pins G).sort (· ≤ ·)
  let S := coords.filter (fun j => decide (F j ≠ none))
  rw [subsets, if_pos le]
  refine List.mem_map.mpr ⟨S, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  funext j
  cases e : F j with
  | none => simp [retain, S, e]
  | some b =>
    have g := u j b e
    have mem : j ∈ coords := by simp [coords, mem_sort, pins, g]
    simp [retain, S, e, mem, g]

def expand (d : ℕ) (L : List (Face I)) : List (Face I) := L.flatMap (subsets d)

theorem expand_length (d : ℕ) (L : List (Face I)) :
    (expand d L).length ≤ L.length * 2^d := by
  induction L with
  | nil => simp [expand]
  | cons G L ih =>
    rw [expand, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.succ_mul, Nat.add_comm (L.length * _)]
    exact Nat.add_le_add (subsets_length d G) ih

theorem expand_bound (d : ℕ) (L : List (Face I)) :
    (faces (expand d L)).card ≤ (L.length + 1) * 2^d := by
  apply (faces_le _).trans
  rw [Nat.succ_mul]
  exact Nat.add_le_add (expand_length d L) (Nat.pow_pos (by decide))

/-- A decoder can even return extra pins. Their values are arbitrary
off the actual path. The width cap is applied before taking subsets. -/
theorem extension_cover {E : Finset (Input I)} {L : List (Face I)} {k : ℕ}
    (fr : Fresh t blank)
    (paths : ∀ x, x ∉ E → ∃ H ∈ L, width H ≤ k ∧ Under (terminal blank t d x) H) :
    Covers (faces (expand k L)) E blank t d := by
  intro p G i v short x good fits
  obtain ⟨H, mem, le, u⟩ := paths x good
  have before := (vertex_terminal v fr short fits).trans u
  exact mem_faces.mpr (.inr (List.mem_flatMap.mpr ⟨H, mem, mem_subsets before le⟩))

theorem terminal_cover {E : Finset (Input I)} {L : List (Face I)} (fr : Fresh t blank)
    (paths : ∀ x, x ∉ E → terminal blank t d x ∈ L) :
    Covers (faces (expand d L)) E blank t d := by
  apply extension_cover fr
  intro x good
  have le := terminal_width fr d x
  rw [width_blank, zero_add] at le
  exact ⟨_, paths x good, le, .refl _⟩

/-- It suffices to encode the final face of the truncated path, with
no condition on intermediate faces, sibling prices or the test order. -/
theorem endpoints {n s : ℕ} {W : Fin n → Input I} {σ δ : ℚ} {E : Finset (Input I)}
    (reg : Regular W σ) (read : List Bool → Face I)
    (t : DT I) (fr : Fresh t blank) (size : t.leaves ≤ s)
    (small : (E.card : ℚ) / Fintype.card (Input I) ≤ δ)
    (paths : ∀ x, x ∉ E → ∃ w : List Bool, w.length ≤ B ∧ read w = terminal blank t d x) :
    let L := expand d (decoded read B)
    let o := learn L W d s t.run
    let data := answers (questions L W) t.run
    Fresh o blank ∧ depth o ≤ d ∧ o.leaves ≤ s ∧
    ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤
      δ + (s : ℚ) / 2^d / 4 + s * σ ∧
    (questions L W).length ≤ 2^(B+1+d) * n ∧
    entries (faces L) (cost W data) d s ≤ 2^(B+1+d) * s := by
  have mem (x : Input I) (good : x ∉ E) : terminal blank t d x ∈ decoded read B := by
    obtain ⟨w, len, eq⟩ := paths x good
    exact List.mem_map.mpr ⟨w, mem_words len, eq⟩
  have bound := expand_bound d (decoded read B)
  rw [show (decoded read B).length + 1 = 2^(B+1) by
    rw [decoded, List.length_map, words_length], ← pow_add] at bound
  exact learn_bound reg t fr size (terminal_cover fr mem) small bound

end Direct.Section.Fit
