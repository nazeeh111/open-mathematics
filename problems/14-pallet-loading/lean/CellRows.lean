import CellFrame

/-!
Finite row computations for the virtual partition theorem.
Reachability is calculated by trying all possible coefficients of a
on a line of given explicit height. The search is short when the
window is given cell by cell.
-/
namespace PalletLoading.Cells.Section

variable {a b W H y p : ℕ} {F : Frame}

def represented (a b y p : ℕ) : Bool :=
  (List.range (y+1)).any fun i =>
    decide (p+a*i ≤ y ∧ (p+a*i)%b = y%b)

theorem represented_iff (pa : 0 < a) (b y p : ℕ) :
    represented a b y p = true ↔ Reaches a b y p := by
  rw [represented,List.any_eq_true]
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨i,(hits_iff b y (p+a*i)).mp (of_decide_eq_true h)⟩
  · rintro ⟨i,j,h⟩
    have lower := Nat.mul_le_mul_right i (show 1 ≤ a from pa)
    rw [Nat.one_mul] at lower
    exact ⟨i,List.mem_range.mpr (by omega),decide_eq_true ((hits_iff b y (p+a*i)).mpr ⟨j,h⟩)⟩

theorem represented_hit (pa : 0 < a) (b y p : ℕ) :
    (represented a b y p = true ↔ reach a b y p = 1) ∧
    (represented a b y p = false ↔ reach a b y p = 0) := by
  by_cases h : Reaches a b y p
  · have e := (represented_iff pa b y p).mpr h
    simp [reach,e,h]
  · have e : represented a b y p = false := by
      cases t : represented a b y p
      · rfl
      · exact False.elim (h ((represented_iff pa b y p).mp t))
    simp [reach,e,h]

def computeEnd (a b y : ℕ) (e : Tape) : ℕ :=
  if e.wall then 0 else
    match live a b y e.contacts with
    | [] => if represented a b y e.low.extent then e.high.depth else e.low.depth
    | f::_ => f.depth

theorem computeEnd_eq (pa : 0 < a) (b y : ℕ) (e : Tape) :
    computeEnd a b y e = border a b y e := by
  unfold computeEnd border
  by_cases h : represented a b y e.low.extent = true
  · have t := (represented_hit pa b y e.low.extent).1.mp h
    cases live a b y e.contacts <;> simp [t,h]
  · have t : represented a b y e.low.extent = false := by simpa using h
    have g := (represented_hit pa b y e.low.extent).2.mp t
    cases live a b y e.contacts <;> simp [g,t]

def computeExtra (a b H y : ℕ) (top : Bool) (e : Contact) : Bool :=
  if top then represented a b y (H-e.depth) else !represented a b y e.depth

private theorem neg_true (t : Bool) : (!t) = true ↔ t = false := by
  cases t <;> decide

theorem extra_eq (pa : 0 < a) (b H y : ℕ) (top : Bool) :
    computeExtra a b H y top = extraBit a b H y top := by
  funext e
  apply Bool.eq_iff_iff.mpr
  cases top
  · simpa only [computeExtra,extraBit,Bool.false_eq_true,if_false,neg_true,
      beq_iff_eq] using (represented_hit pa b y e.depth).2
  · simpa only [computeExtra,extraBit,if_true,beq_iff_eq] using
      (represented_hit pa b y (H-e.depth)).1

def computeItems (a b H y : ℕ) (F : Frame) : List Piece :=
  visible a b y F.inside ++
  selected F.south.contacts (computeExtra a b H y false) marked ++
  selected F.north.contacts (computeExtra a b H y true) marked

theorem computeItems_eq (pa : 0 < a) (b H y : ℕ) (F : Frame) :
    computeItems a b H y F = items a b H y F := by
  rw [computeItems,extra_eq pa,extra_eq pa]
  rfl

def isBlank (a b y : ℕ) (F : Frame) := F.south.wall && !represented a b y 0

theorem isBlank_iff (pa : 0 < a) (b y : ℕ) (F : Frame) :
    isBlank a b y F = true ↔ Blank a b y F := by
  simp only [isBlank,Bool.and_eq_true,neg_true,Blank,(represented_hit pa b y 0).2]

/-- Numerical version of the virtual row theorem. -/
theorem computed_row (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b)
    (size : H < a*b) (h : Tiling a b W H F) (hy : y < H) :
    if isBlank a b y F then computeItems a b H y F = [] else
      ∃ s, (computeItems a b H y F).Perm s ∧
      Line a b (computeEnd a b y F.west) (W-computeEnd a b y F.east) s := by
  rw [computeItems_eq pa,computeEnd_eq pa,computeEnd_eq pa]
  split
  · exact virtual_blank pa pb cop size h hy ((isBlank_iff pa b y F).mp (by assumption))
  · exact virtual_line pa pb cop size h hy ((isBlank_iff pa b y F).not.mp (by assumption))

end PalletLoading.Cells.Section
