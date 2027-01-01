import CellCompletion

/-!
The two slot tables can be recovered using any fixed interleaving
on each side. The formal subtraction used in the reconstruction
is legal even when the chosen interleaving overlaps other pieces.
-/
namespace PalletLoading.Cells.Section

def slotTable (a b : ℕ) (t : Bool) (F : Frame) :=
  starts (other a b t) (width a b t) (origins t F.inside)

/-- Evaluate a mixed table of remaining cells in coordinates which
label a residue by the beginning of its convolution window. -/
def remainder (a b W H : ℕ) (V : Board) (G : Frame) (t : Bool) (i j : ℕ) :=
  let m := other a b t
  let n := width a b t
  score W H (lastResidue m n i) (lastResidue n m j)
    (fun x y => 1 - fixedArray a b W H G x y - V x y)

theorem score_sub (W H : ℕ) (f g : ℕ → ℤ) (T U : Board) :
    score W H f g (fun i j => T i j - U i j) =
      score W H f g T - score W H f g U := by
  simp only [score,mul_sub,Finset.sum_sub_distrib]

variable {a b W H : ℕ} {F G : Frame} {V : Board}

theorem Completion.convolution (h : Completion a b W H V F)
    (pa : 0 < a) (pb : 0 < b) (chosen : SidesFit a b W H G)
    (same : SameBoundary F G) (t : Bool) (i j : ℕ) :
    mixed (other a b t) (width a b t) (slotTable a b t F) i j +
      (origins (!t) F.inside).length = remainder a b W H V G t i j := by
  let m := other a b t
  let n := width a b t
  have pm : 0 < m := by cases t; exact pa; exact pb
  have pn := width_pos pa pb t
  have om : a = m ∨ b = m := by cases t; exact .inl rfl; exact .inr rfl
  have on : a = n ∨ b = n := by cases t; exact .inr rfl; exact .inl rfl
  have eq := h.sum t (lastResidue m n i) (lastResidue n m j)
  have fit := origins_fit h.fit (!t)
  rw [turn_width,turn_other] at fit
  rw [score_mixed (origins_fit h.fit t)] at eq
  unfold lastResidue at eq
  rw [score_uniform pm pn fit, same_fixed_score h.sides chosen same pm pn om on] at eq
  unfold remainder
  dsimp only [lastResidue]
  rw [score_sub,score_sub,←eq]
  unfold slotTable
  dsimp only [m,n]
  omega

theorem Completion.unique_table (h : Completion a b W H V F)
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (sw : W < a*b) (sh : H < a*b)
    (chosen : SidesFit a b W H G) (same : SameBoundary F G)
    (t : Bool) {T : Board} {k : ℤ}
    (norm : NormalTable (other a b t) (width a b t) T)
    (correct : ∀ i j, mixed (other a b t) (width a b t) T i j + k =
      remainder a b W H V G t i j) :
    Agree (other a b t) (width a b t) T (slotTable a b t F) := by
  have pm : 0 < other a b t := by cases t; exact pa; exact pb
  have cp : (other a b t).Coprime (width a b t) := by cases t; exact cop; exact cop.symm
  exact table_unique pm (width_pos pa pb t) cp norm (h.normal pa pb sw sh t)
    (fun i j => (correct i j).trans (h.convolution pa pb chosen same t i j).symm)

/-- No relationship is required between the two tile lists.
The prescribed vacancy mask and the four pairs of side lists are fixed. -/
theorem Completion.same_slots (h : Completion a b W H V F) (g : Completion a b W H V G)
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (sw : W < a*b) (sh : H < a*b)
    (same : SameBoundary F G) (t : Bool) :
    Agree (other a b t) (width a b t) (slotTable a b t G) (slotTable a b t F) := by
  have refl (e : Tape) : SameTape e e := ⟨rfl,rfl,rfl,fun _ => rfl⟩
  exact h.unique_table pa pb cop sw sh g.sides same t (g.normal pa pb sw sh t)
    (g.convolution pa pb g.sides ⟨refl _,refl _,refl _,refl _⟩ t)

theorem Tiling.same_slots (h : Tiling a b W H F) (g : Tiling a b W H G)
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (sw : W < a*b) (sh : H < a*b)
    (same : SameBoundary F G) (t : Bool) :
    Agree (other a b t) (width a b t) (slotTable a b t G) (slotTable a b t F) :=
  h.completion.same_slots g.completion pa pb cop sw sh same t

end PalletLoading.Cells.Section
