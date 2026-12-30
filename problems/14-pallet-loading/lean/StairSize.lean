import StairRecords

/-! The parameters of a checked record are bounded by board
dimensions. For a single grid use the canonical zero slopes. -/

namespace PalletLoading.Support.Sampling.Profile.Runs
open AxisChange

namespace Run

def Canonical (r : Run) := r.times=1 → r.x.slope=0 ∧ r.cols.slope=0

def Bounded (W H : ℕ) (r : Run) :=
  0<r.times ∧ r.times≤H ∧ 0<r.rows ∧ r.rows≤H ∧ 0≤r.y ∧ r.y<H ∧
  0≤r.x.c ∧ r.x.c<W ∧ 0<r.cols.c ∧ r.cols.c≤W ∧
  -(W:ℤ)≤r.x.slope ∧ r.x.slope≤W ∧ -(W:ℤ)≤r.cols.slope ∧ r.cols.slope≤W

variable {W H a b : ℕ} {r : Run}

private theorem positive (ha : 0<a) (hb : 0<b) (t : Bool) :
    (1:ℤ)≤size a b t := by
  cases t
  · exact_mod_cast hb
  · exact_mod_cast ha

private theorem across (ha : 0<a) (hb : 0<b) (h : r.check W H a b=true)
    {i : ℤ} (x : 0≤i) (y : i≤r.last) :
    0≤r.x.eval i ∧ r.x.eval i<W ∧ 0<r.cols.eval i ∧ r.cols.eval i≤W := by
  obtain ⟨left,_,count,right,_⟩ := bounds_at h x y
  have width : (1:ℤ)≤r.width a b := positive ha hb _
  have slots := mul_le_mul_of_nonneg_left width (by omega : 0≤r.cols.eval i)
  rw [mul_one] at slots
  rw [right_val] at right
  omega

theorem size_bound (ha : 0<a) (hb : 0<b)
    (h : r.check W H a b=true) (c : r.Canonical) : r.Bounded W H := by
  obtain ⟨pos,rows,_⟩ := form h
  have last : 0≤r.last := by unfold Run.last; omega
  have start := across ha hb h le_rfl last
  simp only [Form.eval,zero_mul,add_zero] at start
  have x := (bounds_at h le_rfl last).2.1
  have z := (bounds_at h last le_rfl).2.2.2.2
  rw [top_val] at z
  simp only [bottom,Form.eval,zero_mul,add_zero] at x z
  have height : (r.rows:ℤ)≤r.high a b := by
    have m := mul_le_mul_of_nonneg_left (positive hb ha r.turned) (Int.ofNat_nonneg r.rows)
    rw [mul_one] at m
    exact m
  have l := mul_le_mul_of_nonneg_left (show (1:ℤ)≤b by exact_mod_cast hb) last
  rw [mul_one] at l
  have endAt : r.last=(r.times:ℤ)-1 := rfl
  unfold Bounded
  by_cases one : r.times=1
  · have := c one
    omega
  · have next := across ha hb h (by decide : (0:ℤ)≤1) (by omega)
    simp only [Form.eval,one_mul] at next
    omega

end Run
#print axioms Run.size_bound
end PalletLoading.Support.Sampling.Profile.Runs
