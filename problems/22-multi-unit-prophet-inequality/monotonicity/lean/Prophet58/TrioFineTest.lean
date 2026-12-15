import Prophet58.TrioIndex

/-! Exact separation tests for the reciprocals after rounding. Only the
first sixteen tables require a sharpened bound on the line corrections. -/
namespace Prophet58.Trio
open Band (base total)

def tight (m : ℕ) :=
  ∃ p d x y vs, verify m (nominal m) p d x y vs = true ∧
    250*(m+4)^2*total (list vs) ≤ base

def penalty (m : ℕ) := if m ≤ 15 then 6 else 190
def factor (m : ℕ) := 1000*(m+4)^2
def denominatorN (m : ℕ) := factor m*base
def low (m : ℕ) := factor m*nominal m - penalty m*base
def high (m : ℕ) := factor m*nominal m + 3*base
def distance (m : ℕ) := 8*(m+4)*(m+2)

def separated (m : ℕ) := decide (
  high m * low (m+1) + distance m * high m * denominatorN (m+1) <
    distance m * denominatorN m * low (m+1))

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem initial_separation :
    low 0 + 24*denominatorN 0 < 24*low 0 ∧ 2873*high 0 < 3000*denominatorN 0 := by
  decide +kernel

theorem positive : (List.range 212).all (fun m => decide (0 < low m)) = true := by
  decide +kernel

theorem separation : (List.range 211).all separated = true := by
  decide +kernel

theorem low_pos {m : ℕ} (hm : m ≤ 211) : 0 < low m :=
  of_decide_eq_true (List.all_eq_true.mp positive m (List.mem_range.mpr (Nat.lt_succ.mpr hm)))

theorem far {m : ℕ} (hm : m < 211) : separated m = true :=
  List.all_eq_true.mp separation m (List.mem_range.mpr hm)

end Prophet58.Trio
