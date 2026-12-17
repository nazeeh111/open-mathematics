import Prophet58.QuartIndex

/-! Check separation of the reciprocal enclosures with a common error budget. -/
namespace Prophet58.Quart
open Band (base total)

def penalty (_m : ℕ) := 304
def factor (m : ℕ) := 1000*(m+5)^2
def denominatorN (m : ℕ) := factor m*base
def low (m : ℕ) := factor m*nominal m - penalty m*base
def high (m : ℕ) := factor m*nominal m + base
def distance (m : ℕ) := 16*(m+5)*(m+2)

def separated (m : ℕ) := decide (
  high m * low (m+1) + distance m * high m * denominatorN (m+1) <
    distance m * denominatorN m * low (m+1))

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem initial_separation :
    low 0 + 64*denominatorN 0 < 64*low 0 ∧ 31*high 0 < 32*denominatorN 0 := by
  decide +kernel

theorem positive : (List.range 115).all (fun m => decide (0 < low m)) = true := by
  decide +kernel

theorem separation : (List.range 114).all separated = true := by
  decide +kernel

theorem low_pos {m : ℕ} (hm : m ≤ 114) : 0 < low m :=
  of_decide_eq_true (List.all_eq_true.mp positive m (List.mem_range.mpr (Nat.lt_succ.mpr hm)))

theorem far {m : ℕ} (hm : m < 114) : separated m = true :=
  List.all_eq_true.mp separation m (List.mem_range.mpr hm)

end Prophet58.Quart
