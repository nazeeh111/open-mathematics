import CellCached

/-!
The inverse has an exact interpretation even outside the short
window. It returns the true table plus a constant, namely the
number of full periods in the opposite count. The difference
between two genuine answers is therefore constant across slots.
-/
namespace PalletLoading.Cells.Section

variable {a b W H : ℕ} {F G : Frame} {V : Board}

def extraPeriods (a b : ℕ) (F : Frame) (t : Bool) : ℤ :=
  ((origins (!t) F.inside).length : ℤ) / ((a*b : ℕ) : ℤ)

/-- There is no bound on W or H. The additive correction is the same
at every residue of one orientation. -/
theorem Completion.with_offset (h : Completion a b W H V F)
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (chosen : SidesFit a b W H G) (same : SameBoundary F G) (t : Bool)
    (i : ℕ) (hi : i < other a b t) (j : ℕ) (hj : j < width a b t) :
    reconstructed a b W H V G t i j = slotTable a b t F i j + extraPeriods a b F t := by
  let m := other a b t
  let n := width a b t
  have pm : 0 < m := by cases t; exact pa; exact pb
  have pn : 0 < n := width_pos pa pb t
  have cp : m.Coprime n := by cases t; exact cop; exact cop.symm
  have product : m*n = a*b := by
    cases t
    · rfl
    · exact Nat.mul_comm _ _
  have input (x y : ℕ) :
      remainder a b W H V G t (x%m) (y%n) =
      mixed m n (slotTable a b t F) x y + (origins (!t) F.inside).length := by
    rw [←h.convolution pa pb chosen same]
    exact congrArg (fun z => z + ((origins (!t) F.inside).length : ℤ))
      (mixed_index m n (slotTable a b t F) x y)
  have step :
      reconstructed a b W H V G t = readTable m n (remainder a b W H V G t) := by
    simp only [reconstructed,reconstructedCache,read_eq,recover_eq,sampleSum_eq]
    rfl
  have nz : ((m*n : ℕ) : ℤ) ≠ 0 := by
    have := Nat.mul_pos pm pn
    omega
  rw [step,readTable,numerator_exact pm pn cp input,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
    add_comm,Int.add_mul_ediv_left _ _ nz,add_comm,product]
  rfl

theorem Completion.offset_invariant (h : Completion a b W H V F) (g : Completion a b W H V G)
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (same : SameBoundary F G) (t : Bool)
    (i : ℕ) (hi : i < other a b t) (j : ℕ) (hj : j < width a b t) :
    slotTable a b t F i j - slotTable a b t G i j =
    extraPeriods a b G t - extraPeriods a b F t := by
  have r (e : Tape) : SameTape e e := ⟨rfl,rfl,rfl,fun _ => rfl⟩
  have f := h.with_offset pa pb cop g.sides same t i hi j hj
  have q := g.with_offset pa pb cop g.sides ⟨r _,r _,r _,r _⟩ t i hi j hj
  omega

theorem Completion.small_opposite (h : Completion a b W H V F)
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (chosen : SidesFit a b W H G) (same : SameBoundary F G) (t : Bool)
    (small : (origins (!t) F.inside).length < a*b) :
    Agree (other a b t) (width a b t)
      (reconstructed a b W H V G t) (slotTable a b t F) := by
  intro i hi j hj
  rw [h.with_offset pa pb cop chosen same t i hi j hj,extraPeriods,
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr small),add_zero]

end PalletLoading.Cells.Section
