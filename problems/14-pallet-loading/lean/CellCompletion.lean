import CellCounts
import CellShuffles

/-!
The geometric hypotheses of the residue-table lemma allow a common
mask of prescribed vacancies. Geometry is encoded by integer cell
multiplicities, so all statements include corners of zero extent.
-/
namespace PalletLoading.Cells.Section

open Finset

structure SidesFit (a b W H : ℕ) (F : Frame) : Prop where
  west : Proper a b H W F.west
  east : Proper a b H W F.east
  south : Proper a b W H F.south
  north : Proper a b W H F.north

/-- Below, V can be the zero array. The equation forces a nonnegative
integer V to have values 0 or 1 wherever a completion exists. -/
structure Completion (a b W H : ℕ) (V : Board) (F : Frame) : Prop where
  sides : SidesFit a b W H F
  fit : FitsInside a b W H F.inside
  weight : ∀ i < W, ∀ j < H, 0 ≤ V i j
  cells : ∀ i < W, ∀ j < H, load a b W H F i j + V i j = 1

variable {a b W H m n : ℕ} {F G : Frame} {V : Board}

theorem Tiling.completion (h : Tiling a b W H F) :
    Completion a b W H (fun _ _ => 0) F where
  sides := ⟨h.west,h.east,h.south,h.north⟩
  fit := h.inside
  weight := fun _ _ _ _ => le_rfl
  cells := fun i hi j hj => by rw [h.cover i hi j hj,add_zero]

theorem same_fixed_score (hf : SidesFit a b W H F) (hg : SidesFit a b W H G)
    (same : SameBoundary F G) (pm : 0 < m) (pn : 0 < n)
    (om : a = m ∨ b = m) (on : a = n ∨ b = n) (i j : ℕ) :
    score W H (indicator m i) (indicator n j) (fixedArray a b W H F) =
      score W H (indicator m i) (indicator n j) (fixedArray a b W H G) := by
  unfold fixedArray
  simp only [score_add]
  rw [panel_same hf.west hg.west same.west pn on,
      panel_same hf.east hg.east same.east pn on,
      horizon_same hf.south hg.south same.south pm om,
      horizon_same hf.north hg.north same.north pm om]

theorem total_nonneg {α : Type*} (s : List α) (f : α → ℤ) (nonneg : ∀ u, 0 ≤ f u) :
    0 ≤ total s f := by
  induction s with
  | nil => exact le_rfl
  | cons u r ih => rw [total_cons]; exact add_nonneg (nonneg u) ih

theorem interval_nonneg (p w x : ℕ) : 0 ≤ inStrip p w x := by
  unfold inStrip
  split <;> decide

theorem fixed_nonneg (a b W H : ℕ) (F : Frame) (i j : ℕ) :
    0 ≤ fixedArray a b W H F i j := by
  unfold fixedArray sidePanel horizon sideRun edge strip
  repeat' first | apply add_nonneg | apply total_nonneg | intro u
  all_goals exact Int.mul_nonneg (interval_nonneg _ _ _) (interval_nonneg _ _ _)

theorem score_nonneg (h : ∀ i < W, ∀ j < H, 0 ≤ V i j) :
    0 ≤ score W H (fun _ => 1) (fun _ => 1) V := by
  unfold score
  apply nonnegative_sum
  intro i hi
  apply nonnegative_sum
  intro j hj
  simpa using h i hi j hj

/-- A physical covering gives an equality against arbitrary row and
column weights. The two terms on the right are the non-interior area. -/
theorem Completion.sum (h : Completion a b W H V F) (t : Bool) (f g : ℕ → ℤ) :
    score W H f g (tiles (width a b t) (other a b t) (origins t F.inside)) +
      score W H f g (tiles (other a b t) (width a b t) (origins (!t) F.inside)) +
      score W H f g (fixedArray a b W H F) + score W H f g V =
      score W H f g (fun _ _ => 1) := by
  rw [←score_add,←score_add,←score_add]
  apply score_congr
  intro i hi j hj
  have val := h.cells i hi j hj
  rw [physical] at val
  cases t
  · exact val
  · dsimp only [width,other,Bool.not_true,if_true]
    rw [add_comm (tiles _ _ _ i j) (tiles _ _ _ i j)]
    exact val

theorem Completion.small (h : Completion a b W H V F) (pa : 0 < a) (pb : 0 < b)
    (sw : W < a*b) (sh : H < a*b) (t : Bool) :
    (origins t F.inside).length < other a b t * width a b t := by
  have g := h.sum t (fun _ => 1) (fun _ => 1)
  have right := origins_fit h.fit (!t)
  rw [turn_width,turn_other] at right
  rw [score_area (origins_fit h.fit t),score_area right] at g
  have pf := score_nonneg (W:=W) (H:=H) (V:=fixedArray a b W H F)
    (fun i _ j _ => fixed_nonneg _ _ _ _ _ i j)
  have pv := score_nonneg h.weight
  have full : score W H (fun _ => 1) (fun _ => 1) (fun _ _ => 1) =
      ((W*H : ℕ) : ℤ) := by
    simp [score,Int.ofNat_mul]
  have period : width a b t * other a b t = a*b := by
    cases t <;> simp [width,other,Nat.mul_comm]
  rw [full,period] at g
  rw [Nat.mul_comm,period]
  have less : W*H < a*b*(a*b) := by
    have e := Nat.mul_le_mul_left W (Nat.le_of_lt sh)
    exact lt_of_le_of_lt e (Nat.mul_lt_mul_of_pos_right sw (Nat.mul_pos pa pb))
  exact Nat.lt_of_mul_lt_mul_right (show (origins t F.inside).length * (a*b) < a*b*(a*b)
    by omega)

theorem Completion.normal (h : Completion a b W H V F) (pa : 0 < a) (pb : 0 < b)
    (sw : W < a*b) (sh : H < a*b) (t : Bool) :
    NormalTable (other a b t) (width a b t)
      (starts (other a b t) (width a b t) (origins t F.inside)) := by
  have pm : 0 < other a b t := by cases t; exact pa; exact pb
  exact starts_normal pm (width_pos pa pb t) (h.small pa pb sw sh t)

end PalletLoading.Cells.Section
