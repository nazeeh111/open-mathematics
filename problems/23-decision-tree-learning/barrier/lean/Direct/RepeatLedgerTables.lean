import Direct.RepeatCut
import Direct.RepeatPivotInfluence
import Direct.RepeatMeasure

/-!
# Tables of conditional pivotal probabilities

At a pinned face we divide the influence in each free direction by D.
Restricting the target tree bounds the sum of these probabilities.
Conditioning on one additional free coordinate gives the splitting
identity, which we then iterate for a uniformly chosen subset of the
still free coordinates of B. The entire table uses a fixed pattern on B
even at arguments outside the support of that averaging law.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Ledger

open Cut (Face Fits pin)
variable {I : Type}

def values (F : Face I) : Input I := fun i => (F i).getD false

def impose (F : Face I) (x : Input I) : Input I := fun i => (F i).getD (x i)

/-- Replace every pinned test by the indicated branch. -/
def restrictTree (F : Face I) : UniformBarrier.Tree I → UniformBarrier.Tree I
  | .leaf b => .leaf b
  | .ask j l r =>
    match F j with
    | none => .ask j (restrictTree F l) (restrictTree F r)
    | some false => restrictTree F l
    | some true => restrictTree F r

theorem restrict_run (F : Face I) (t : UniformBarrier.Tree I) :
    (restrictTree F t).run = t.run ∘ impose F := by
  funext x
  induction t with
  | leaf b => rfl
  | ask i l r il ir =>
    cases e : F i with
    | none => simp [restrictTree, e, UniformBarrier.Tree.run, impose, il, ir]
    | some b => cases b <;> simp [restrictTree, e, UniformBarrier.Tree.run, impose, il, ir]

theorem restrict_size (F : Face I) (t : UniformBarrier.Tree I) :
    (restrictTree F t).leaves ≤ t.leaves := by
  induction t with
  | leaf b => exact le_rfl
  | ask i l r il ir =>
    rw [restrictTree, UniformBarrier.Tree.leaves]
    cases F i with
    | none => exact Nat.add_le_add il ir
    | some b =>
      cases b
      · exact il.trans (Nat.le_add_right _ _)
      exact ir.trans (Nat.le_add_left _ _)

variable [DecidableEq I] [Fintype I]

def mask (F : Face I) := univ.filter fun i => F i ≠ none

omit [DecidableEq I] in
theorem mask_mem {F : Face I} {i : I} : i ∈ mask F ↔ F i ≠ none := by
  simp [mask]

theorem pin_mask (F : Face I) (i : I) (b : Bool) :
    mask (pin F i b) = insert i (mask F) := by
  ext j
  by_cases e : j = i <;> simp [mask_mem, pin, e]

theorem in_face (F : Face I) (x : Input I) :
    x ∈ Pivot.face (mask F) (values F) ↔ Fits F x := by
  simp only [Pivot.face, mem_filter, mem_univ, true_and, Agrees, mask_mem, values]
  constructor
  · intro h i b e
    simpa [e] using h i (by simp [e])
  intro h i hi
  cases e : F i with
  | none => exact (hi e).elim
  | some b => exact h i b e

/-- Number of pivotal cube words obeying the pins. -/
def raw (f : Input I → Bool) (F : Face I) (j : I) :=
  (Pivot.face (mask F) (values F) ∩ Pivot.pivots f j).card

theorem raw_split (f : Input I → Bool) (F : Face I) (i j : I)
    (free : F i = none) :
    raw f F j = raw f (pin F i false) j + raw f (pin F i true) j := by
  let E := Pivot.face (mask F) (values F) ∩ Pivot.pivots f j
  have split := filter_card_add_filter_neg_card_eq_card (s := E) (fun x => x i = false)
  refine split.symm.trans (congrArg₂ Nat.add (congrArg Finset.card ?_) (congrArg Finset.card ?_))
  all_goals
    ext x
    cases hx : x i <;> simp [E, in_face, Cut.fits_pin free, hx]

/-- The conditional influence multiplied by the size of the whole cube,
zero on directions that cannot be asked again. -/
def scaled (f : Input I → Bool) (F : Face I) (j : I) : ℕ :=
  if F j = none then raw f F j * 2^(mask F).card else 0

theorem scaled_le (f : Input I → Bool) (F : Face I) (j : I) :
    scaled f F j ≤ (Pivot.pivots (f ∘ impose F) j).card := by
  unfold scaled
  split
  · rename_i free
    let E := Pivot.face (mask F) (values F) ∩ Pivot.pivots f j
    let restore (x : Input I) (p : mask F → Bool) := overwrite (mask F) x p
    have undo (x : Input I) (hx : x ∈ E) (p : mask F → Bool) (b : Bool) :
        impose F (Pivot.endpoint j b (restore x p)) = Pivot.endpoint j b x := by
      have fits := (in_face F x).mp (mem_inter.mp hx).1
      funext k
      by_cases eq : k = j
      · simp [eq, impose, Pivot.endpoint, free]
      cases e : F k with
      | none => simp [impose, Pivot.endpoint, eq, restore, overwrite, mask_mem, e]
      | some a => simp [impose, e, Pivot.endpoint, eq, fits k a e]
    have live (x : Input I) (hx : x ∈ E) (p : mask F → Bool) :
        restore x p ∈ Pivot.pivots (f ∘ impose F) j := by
      simpa only [Pivot.pivots, mem_filter, mem_univ, Function.comp_apply, undo x hx p] using
        (mem_inter.mp hx).2
    let code : E × (mask F → Bool) → ↥(Pivot.pivots (f ∘ impose F) j) :=
      fun z => ⟨restore z.1.val z.2, live _ z.1.property z.2⟩
    suffices inj : Function.Injective code by
      simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool,
        E, raw] using Fintype.card_le_of_injective code inj
    rintro ⟨⟨x, hx⟩, p⟩ ⟨⟨y, hy⟩, q⟩ h
    have eq : restore x p = restore y q := congrArg Subtype.val h
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext k
      by_cases hk : k ∈ mask F
      · exact ((mem_filter.mp (mem_inter.mp hx).1).2 k hk).trans
          ((mem_filter.mp (mem_inter.mp hy).1).2 k hk).symm
      simpa [restore, overwrite, hk] using congrFun eq k
    funext k
    simpa [restore, overwrite] using congrFun eq k.val
  exact Nat.zero_le _

/-- Table entries are real probabilities in the units of the list theorem. -/
def score (f : Input I → Bool) (D : ℕ) (F : Face I) (j : I) : ℝ :=
  (scaled f F j : ℝ) / ((Fintype.card (Input I) * D : ℕ) : ℝ)

theorem score_nonneg (f : Input I → Bool) (D : ℕ) (F : Face I) (j : I) :
    0 ≤ score f D F j := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem score_budget (t : UniformBarrier.Tree I) {D : ℕ} (pos : 0 < D) (small : t.leaves ≤ 2^D)
    (F : Face I) : (∑ j, score t.run D F j) ≤ 1 := by
  have den : (0 : ℝ) < ((Fintype.card (Input I) * D : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos pos)
  have bd := Pivot.total_influence (restrictTree F t) ((restrict_size F t).trans small)
  rw [restrict_run] at bd
  unfold score
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, ← Nat.cast_sum, div_le_iff₀ den, one_mul, Nat.cast_le]
  exact (sum_le_sum fun j _ => scaled_le t.run F j).trans bd

theorem score_split (f : Input I → Bool) (D : ℕ) (F : Face I) (i j : I)
    (free : F i = none) (different : j ≠ i) :
    score f D F j = (score f D (pin F i false) j + score f D (pin F i true) j) / 2 := by
  have off (b : Bool) : pin F i b j = F j := by simp [pin, different]
  have fresh : i ∉ mask F := by simp [mask_mem, free]
  by_cases h : F j = none
  · simp only [score, scaled, off, h, if_true, pin_mask, card_insert_of_not_mem fresh,
      pow_succ, raw_split f F i j free, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  simp [score, scaled, off, h]

/-- Free positions of the common set at a specified prefix. -/
def freeSet (B : Finset I) (F : Face I) : Finset B :=
  univ.filter fun i => F i = none

/-- Complete B by a fixed pattern flipped on x, ignoring all previous
pins on B. The table therefore reveals no earlier decisions inside B. -/
def stamp (B : Finset I) (F : Face I) (z : B → Bool) (x : Finset B) : Face I :=
  fun j => if hj : j ∈ B then
    some (if (⟨j, hj⟩ : B) ∈ x then !(z ⟨j, hj⟩) else z ⟨j, hj⟩)
    else F j

/-- Leave the specified coordinates of B unpinned. -/
def release (B : Finset I) (F : Face I) (z : B → Bool) (s : Finset B) : Face I :=
  fun j => if hj : j ∈ B then
    if (⟨j, hj⟩ : B) ∈ s then none else some (z ⟨j, hj⟩)
    else F j

omit [Fintype I] in
theorem stamp_insert (B : Finset I) (F : Face I) (z : B → Bool) (x : Finset B)
    (i : B) (fresh : i ∉ x) :
    stamp B F z (insert i x) = stamp B F (Function.update z i (!(z i))) x := by
  funext j
  by_cases hj : j ∈ B
  · let k : B := ⟨j, hj⟩
    by_cases eq : k = i
    · subst i
      simp [stamp, hj, k] at fresh ⊢
      simp [fresh]
    simp [stamp, hj, show (⟨j, hj⟩ : B) ≠ i from eq]
  simp [stamp, hj]

omit [Fintype I] in
theorem release_pin (B : Finset I) (F : Face I) (z : B → Bool) (s : Finset B)
    (i : B) (fresh : i ∉ s) (b : Bool) :
    pin (release B F z (insert i s)) i.val b =
      release B F (Function.update z i b) s := by
  funext j
  by_cases eq : j = i.val
  · subst j
    simp [pin, release, fresh]
  by_cases hj : j ∈ B
  · have ne : (⟨j, hj⟩ : B) ≠ i := fun h => eq (congrArg Subtype.val h)
    simp [pin, release, eq, hj, ne]
  simp [pin, release, eq, hj]

/-- Averaging over a fair subset of s restores precisely the free
coordinates in s. The tested name must lie outside B. -/
theorem score_avg_release (f : Input I → Bool) (D : ℕ) (B : Finset I) (F : Face I)
    (z : B → Bool) (s : Finset B) (j : I) (out : j ∉ B) :
    Lists.avg s (fun x => score f D (stamp B F z x) j) =
      score f D (release B F z s) j := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    have e : stamp B F z ∅ = release B F z ∅ := by
      funext k
      simp [stamp, release]
    unfold Lists.avg
    rw [sum_eq_single ∅]
    · simp [Lists.fair, e]
    · intro x _ ne
      simp [Lists.fair, ne]
    simp
  | @insert i s fresh ih =>
    have free : release B F z (insert i s) i = none := by simp [release]
    have ne : j ≠ i.val := fun e => out (e.symm ▸ i.property)
    let z' := Function.update z i (!(z i))
    have second : (∑ x, Lists.fair s x * score f D (stamp B F z (insert i x)) j) =
        score f D (release B F z' s) j := by
      rw [← ih z']
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : i ∈ x
      · have miss : ¬ x ⊆ s := fun sub => fresh (sub hx)
        simp [Lists.fair, miss]
      rw [stamp_insert B F z x i hx]
    have old : Function.update z i (z i) = z := Function.update_eq_self _ _
    rw [Lists.avg, (Lists.measure_laws B).fair_insert s i fresh, second]
    change (Lists.avg s (fun x => score f D (stamp B F z x) j) +
      score f D (release B F z' s) j) / 2 = _
    rw [ih, score_split f D _ _ _ free ne, release_pin _ _ _ _ _ fresh,
      release_pin _ _ _ _ _ fresh]
    unfold z'
    cases e : z i
    · simp [e, show Function.update z i false = z from e ▸ old]
    simp only [Bool.not_true]
    rw [show Function.update z i true = z from e ▸ old, add_comm]

theorem score_avg (f : Input I → Bool) (D : ℕ) (B : Finset I) (F : Face I)
    (z : B → Bool) (j : I) (out : j ∉ B)
    (agree : ∀ i : B, F i ≠ none → F i = some (z i)) :
    Lists.avg (freeSet B F) (fun x => score f D (stamp B F z x) j) =
      score f D F j := by
  have eq : release B F z (freeSet B F) = F := by
    funext k
    by_cases hk : k ∈ B
    · by_cases free : F k = none
      · simp [release, freeSet, hk, free]
      simpa [release, freeSet, hk, free] using (agree ⟨k, hk⟩ free).symm
    simp [release, hk]
  rw [score_avg_release f D B F z _ j out, eq]

end Direct.Repetition.Ledger
