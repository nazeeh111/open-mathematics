import ShellPanels

/-!
Nested shells for tiles of sides d and d+1. Shell indices start at
zero on the inside. The lower row count is an arbitrary function of
this index, bounded by d. The profile fixes the hole position.
-/

namespace PalletLoading.Shells
open Lines Grids Samples Finset

def width (d q : ℕ) := q*(d*(d+1))+d+2
def height (d q : ℕ) := d*(q*(d+1)+1)
def capacity (d q : ℕ) := q^2*(d*(d+1))+2*q*(d+1)+1

def levels (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => levels f q + f q

def gap (d : ℕ) (f : ℕ → ℕ) (q : ℕ) : Box :=
  ⟨(q+1)*(d+1), levels f q*(d+1), 1, d⟩

def grids (d : ℕ) (f : ℕ → ℕ) : ℕ → List Box
  | 0 => [⟨0,0,d+1,d⟩]
  | q+1 =>
    rim (width d q) (height d q) (d+1) ((d-2)*(d+1))
      (f q*(d+1)) ((d-f q)*(d+1)) ++
        (grids d f q).map (move (d+1) (f q*(d+1)))

theorem grid_count (d : ℕ) (f : ℕ → ℕ) (q : ℕ) :
    (grids d f q).length = 5*q+1 := by
  induction q with
  | zero => simp [grids]
  | succ q ih =>
    simp only [grids, List.length_append, List.length_map, ih,
      show (rim (width d q) (height d q) (d+1) ((d-2)*(d+1))
        (f q*(d+1)) ((d-f q)*(d+1))).length = 5 from rfl]
    omega

private theorem middle (d q : ℕ) (hd : 2 ≤ d) :
    width d q + (d-2)*(d+1) = d*(q*(d+1)+d) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr,Nat.add_sub_cancel_left]
  unfold width
  ring

private theorem shift_gap (d q : ℕ) (f : ℕ → ℕ) :
    move (d+1) (f q*(d+1)) (gap d f q) = gap d f (q+1) := by
  simp only [move, gap, levels, Nat.succ_mul, Nat.add_mul]

/-- The hole is free in a collection of disjoint rectangular arrays.
Their area together with the hole area equals the area of the board. -/
theorem nested (d : ℕ) (hd : 2 ≤ d) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ d) (q : ℕ) :
    Panel (width d q) (height d q) d (d+1) (gap d f q) (grids d f q) := by
  induction q with
  | zero =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [Within, gap, width, height, levels]
    · simp [grids, Within, width, height]
    · simp [grids, Aligned]
    · simp [grids, Apart, gap]
    · simp [grids]
    · simp [grids, Weight, gap, width, height]
      ring
  | succ q ih =>
    have w : (d+1)+(width d q+(d-2)*(d+1))+(d+1) = width d (q+1) := by
      rw [middle d q hd]
      unfold width
      ring
    have h : f q*(d+1)+height d q+(d-f q)*(d+1) = height d (q+1) := by
      have hq := hf q
      rw [add_right_comm, ← Nat.add_mul, show f q+(d-f q)=d by omega]
      unfold height
      ring
    have result := ih.wrap
      (show d ∣ width d q+(d-2)*(d+1) by
        rw [middle d q hd]
        exact Nat.dvd_mul_right _ _)
      (Nat.dvd_mul_right d (q*(d+1)+1))
      (Nat.dvd_mul_left _ _)
      (Nat.dvd_mul_left (d+1) (f q))
      (Nat.dvd_mul_left (d+1) (d-f q))
      (by rw [h]; exact Nat.dvd_mul_right _ _)
    rw [w,h,shift_gap] at result
    exact result

theorem area_exact (d q : ℕ) :
    width d q * height d q = capacity d q * (d*(d+1)) + d := by
  unfold width height capacity
  ring

theorem packed (d : ℕ) (hd : 2 ≤ d) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ d) (q : ℕ) :
    RealPacks (width d q) (height d q) d (d+1) (capacity d q) := by
  have p := nested d hd f hf q
  have g := list_cert _ p.align p.inside p.disjoint
  have wt : ((grids d f q).map Weight).sum = capacity d q * (d*(d+1)) := by
    have a := p.area
    rw [area_exact] at a
    have b : ((grids d f q).map Weight).sum + d = capacity d q*(d*(d+1))+d := by
      simpa only [Weight,gap,one_mul] using a
    exact Nat.add_right_cancel b
  rw [wt] at g
  exact g.sound (by omega) (by omega)

end PalletLoading.Shells
