import Direct.SectionFitCompare
import Direct.FitDisc

/-!
# A finite membership transcript for the fit

First list the words obtained by overwriting sample centers on the
decoded faces, including the empty face. Ask each distinct word once.
The optimizer then sees the recorded answers alone. Distinct sample
indices retain their multiplicities even when the words coincide.
-/

open Finset UniformBarrier
namespace Direct.Section.Fit
open Direct.Fit Repetition.Cut Repetition.Prune

variable {I : Type} [Fintype I] {n : ℕ} {L : List (Face I)} {W : Fin n → Input I}
    {F : Face I} {σ : ℚ}

def keys (L : List (Face I)) : List (Face I) := (blank :: L).dedup

def faces (L : List (Face I)) : Finset (Face I) := (keys L).toFinset

theorem mem_faces : F ∈ faces L ↔ F = blank ∨ F ∈ L := by
  rw [faces, List.mem_toFinset, keys, List.mem_dedup, List.mem_cons]

theorem root_mem (L : List (Face I)) : blank ∈ faces L :=
  mem_faces.mpr (.inl rfl)

theorem faces_card (L : List (Face I)) : (faces L).card = (keys L).length :=
  List.toFinset_card_of_nodup (List.nodup_dedup _)

theorem faces_le (L : List (Face I)) : (faces L).card ≤ L.length + 1 := by
  have eq : faces L = (blank :: L).toFinset := by
    ext F
    rw [mem_faces, List.mem_toFinset, List.mem_cons]
  rw [eq]
  exact (blank :: L).toFinset_card_le

/-- Inputs to ask in one batch, once the list of described faces is fixed. -/
def questions (L : List (Face I)) (W : Fin n → Input I) : List (Input I) :=
  ((keys L ×ˢ List.ofFn W).map fun p => write p.1 p.2).dedup

theorem questions_nodup (L : List (Face I)) (W : Fin n → Input I) :
    (questions L W).Nodup := List.nodup_dedup _

theorem questions_bound (L : List (Face I)) (W : Fin n → Input I) :
    (questions L W).length ≤ (faces L).card * n := by
  rw [questions, faces_card]
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_map, List.length_product, List.length_ofFn]

theorem mem_questions (mem : F ∈ faces L) (W : Fin n → Input I) (j : Fin n) :
    write F (W j) ∈ questions L W := by
  rw [questions, List.mem_dedup]
  exact List.mem_map.mpr ⟨(F, W j), List.mem_product.mpr
    ⟨List.mem_toFinset.mp mem, List.mem_ofFn.mpr ⟨j, rfl⟩⟩, rfl⟩

def answers (qs : List (Input I)) (f : Input I → Bool) : List (Input I × Bool) :=
  qs.map fun x => (x, f x)

def label (x : Input I) : List (Input I × Bool) → Bool
  | [] => false
  | (y, b) :: rest => if x = y then b else label x rest

theorem label_answers (f : Input I → Bool) {x : Input I} {qs : List (Input I)}
    (mem : x ∈ qs) : label x (answers qs f) = f x := by
  induction qs with
  | nil => simp at mem
  | cons y qs ih =>
    rw [answers, List.map_cons, label]
    by_cases e : x = y
    · rw [if_pos e, e]
    rw [if_neg e]
    exact ih ((List.mem_cons.mp mem).resolve_left e)

/-- Scoring uses only the transcript and the sample centers. -/
def cost (W : Fin n → Input I) (data : List (Input I × Bool)) : Face I → Bool → ℚ :=
  fee W fun x => label x data

theorem cost_eq (f : Input I → Bool) (mem : F ∈ faces L) (b : Bool) :
    cost W (answers (questions L W) f) F b = fee W f F b := by
  unfold cost fee empirical
  exact congrArg (· / (Fintype.card (Fin n) : ℚ)) (sum_congr rfl fun j _ =>
    congrArg (fun y => disagree y b) (label_answers f (mem_questions mem W j)))

variable [LinearOrder I]

private theorem stop_fee (f : Input I → Bool) (F : Face I) (reg : Regular W σ) :
    ∃ b, fee W f F b ≤ 1/2 := by
  haveI := reg.nonempty
  have pos : (Fintype.card (Fin n) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have complement (a : Bool) : disagree a false + disagree a true = 1 := by
    cases a <;> norm_num [disagree]
  have both : fee W f F false + fee W f F true = 1 := by
    rw [fee, fee, empirical, empirical, ← add_div, ← sum_add_distrib]
    simp only [complement, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self pos]
  by_cases h : fee W f F false ≤ 1/2
  · exact ⟨false, h⟩
  exact ⟨true, by linarith only [both, h]⟩

theorem estimates (reg : Regular W σ) (L : List (Face I)) (t : DT I) {s : ℕ}
    (size : t.leaves ≤ s) :
    Estimates (faces L) t.run (cost W (answers (questions L W) t.run)) (s * σ) := by
  constructor
  · intro F mem
    obtain ⟨b, h⟩ := stop_fee t.run F reg
    exact ⟨b, by rw [cost_eq _ mem]; exact h⟩
  · intro F mem b pure
    rw [cost_eq _ mem]
    have same (x : Input I) : t.run (write F x) = b := pure _ (write_fits F x)
    simp [fee, empirical, same, disagree]
  · intro F mem b
    rw [cost_eq _ mem]
    have low := (abs_le.mp (reg.fee_le t size F b)).1
    linarith only [low]

end Direct.Section.Fit
