import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

/-! Integer consequences of the displayed inequalities on order sixteen.
The input inequalities are explicit arguments of these lemmas. This
module does not formalize their combinatorial or computational proofs. -/
namespace IrvingLeather.GateArithmetic

def scale := 10^17
def fixed := 2911450365122239581864
def rest := 1839674220059560

/-- Clear the factor two from averaging the two sides. A shared
endpoint is counted by one degree 13 and two degrees 14, and distinct
endpoints by four degrees 14. -/
theorem holePrice (p q : ℕ)
    (holes : (p = 1 ∧ q = 2) ∨ (p = 0 ∧ q = 4)) :
    2 * 2147128527779849216 ≤ 1512743838422066688*p + 1390756608568815872*q := by
  omega

theorem swapPrice :
    3 * 4607788977924151096 = 3 * 2 * 13 * 9 * 17294318629045292 +
        64 * (13730984104298094 + 2798659983239522 + 9763406790316420) := by
  decide

theorem triple_price (v : ℕ)
    (cert : 3003 * (scale * v + 2147128527779849216) ≤ 3003 * fixed + rest) :
    v ≤ 29093 := by
  unfold scale fixed rest at cert
  omega

theorem triple_swap_price (v : ℕ)
    (cert : 3003 * (scale * v + 2147128527779849216 + 4607788977924151096) ≤
            3003 * fixed + rest) : v ≤ 29046 := by
  unfold scale fixed rest at cert
  omega

/-- If a large step occurs at 119 events and 55 steps, the number
of required swaps exhausts the whole supply of events. -/
theorem allSwaps (m z swaps : ℕ) (hm : m = 119) (hz : z = 55)
    (lo : 8 + 2*z + 1 ≤ swaps) (hi : swaps ≤ m) : swaps = m := by omega

def charge (m u v f : ℕ) :=
  1 + m + u + v + (127102368*v + 244971557*f)/10000000

theorem charge_le {m u v f M U V F : ℕ} (hm : m ≤ M)
    (hu : u ≤ U) (hv : v ≤ V) (hf : f ≤ F) :
    charge m u v f ≤ charge M U V F := by
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hm 1) hu) hv)
    (Nat.div_le_div_right (Nat.add_le_add (Nat.mul_le_mul_left _ hv)
      (Nat.mul_le_mul_left _ hf)))

theorem low (m u v z f : ℕ) (small : m ≤ 65)
    (p : u ≤ 1389) (q : v ≤ 12602) (size : z = 0 ∨ 8 + 2*z ≤ m)
    (cuts : z ≤ 28 → f ≤ 700) :
    charge m u v f ≤ 191379 := by
  exact le_trans (charge_le small p q (cuts (by omega))) (by decide)

private theorem z54 {m z swaps : ℕ} (steps : z = 0 ∨ 8 + 2*z ≤ swaps)
    (used : swaps ≤ m) (cap : m ≤ 117) : z ≤ 54 := by omega

private theorem z55 {m z swaps : ℕ} (steps : z = 0 ∨ 8 + 2*z ≤ swaps)
    (used : swaps ≤ m) (cap : m = 119) (lo : ¬ z ≤ 53) (mid : z ≠ 54) : z = 55 := by
  omega

private theorem large54 {m z swaps : ℕ} (used : swaps ≤ m)
    (needed : 8 + 2*z + 1 ≤ swaps) (cap : m ≤ 118) : z ≤ 54 := by omega

private theorem large55 {m z swaps : ℕ} (used : swaps ≤ m)
    (needed : 8 + 2*z + 1 ≤ swaps) (cap : m ≤ 120) : z ≤ 55 := by omega

private theorem remaining {m : ℕ} (cap : m ≤ 120)
    (a : ¬ m ≤ 116) (b : m ≠ 117) (c : m ≠ 118) (d : m ≠ 119) :
    m = 120 := by omega

private theorem high {z : ℕ} (hi : ¬ z ≤ 54) : 54 ≤ z := by omega
private theorem high' {z : ℕ} (hi : ¬ z ≤ 55) : 55 ≤ z := by omega

private theorem binary54 {m z : ℕ} (cap : m ≤ 119) (lo : 54 ≤ z) :
    m ≤ 8+2*z+3 := by omega

private theorem binary55 {m z : ℕ} (cap : m ≤ 120) (lo : 55 ≤ z) :
    m ≤ 8+2*z+3 := by omega

/-- Assemble the seven cases. With no full cut use z = f = 0 and
large = false. For a nonempty chain, large records a step changing
at least three swaps. -/
theorem terminal (m z u v f swaps J : ℕ) (large : Bool)
    (capacity : m ≤ 120)
    (used : swaps ≤ m)
    (steps : z = 0 ∨ 8 + 2*z ≤ swaps)
    (extra : large = true → 8 + 2*z + 1 ≤ swaps)
    (binary : large = false → 54 ≤ z → m ≤ 8+2*z+3 → J ≤ 195472 + 7*14432)
    (p116 : m ≤ 116 → u ≤ 3006 ∧ v ≤ 29083)
    (p117 : m = 117 → u ≤ 3038 ∧ v ≤ 28911)
    (p118 : m = 118 → u ≤ 3057 ∧ v ≤ 29036)
    (p119 : m = 119 → u ≤ 3076 ∧ v ≤ 29093)
    (p120 : m = 120 → u ≤ 3084 ∧ v ≤ 28994)
    (ps : m = 119 → swaps = m → v ≤ 29046)
    (c53 : z ≤ 53 → f ≤ 1547)
    (c54 : z ≤ 54 → f ≤ 1588)
    (c55 : z ≤ 55 → f ≤ 1638)
    (e54 : z = 54 → large = true → f ≤ 1583)
    (e55 : z = 55 → large = true → f ≤ 1613)
    (bound : J ≤ charge m u v f) : J ≤ 440937 := by
  have reg (lo : 54 ≤ z) (hi : m ≤ 8+2*z+3) (h : large = false) :
      J ≤ 440937 := (binary h lo hi).trans (by decide)
  by_cases a : m ≤ 116
  · have g := z54 steps used (a.trans (by decide))
    exact bound.trans ((charge_le a (p116 a).1 (p116 a).2 (c54 g)).trans (by decide))
  by_cases b : m = 117
  · have g := z54 steps used b.le
    exact bound.trans ((charge_le b.le (p117 b).1 (p117 b).2 (c54 g)).trans (by decide))
  by_cases c : m = 118
  · by_cases hi : z ≤ 54
    · exact bound.trans ((charge_le c.le (p118 c).1 (p118 c).2 (c54 hi)).trans (by decide))
    · cases hs : large with
      | false => exact reg (high hi) (binary54 (c.le.trans (by decide)) (high hi)) hs
      | true => exact (hi (large54 used (extra hs) c.le)).elim
  by_cases d : m = 119
  · obtain ⟨h,k⟩ := p119 d
    by_cases lo : z ≤ 53
    · exact bound.trans ((charge_le d.le h k (c53 lo)).trans (by decide))
    cases hs : large with
    | false =>
      have q : 54 ≤ z := lt_of_not_ge lo
      exact reg q (binary54 d.le q) hs
    | true =>
      by_cases r : z = 54
      · exact bound.trans ((charge_le d.le h k (e54 r hs)).trans (by decide))
      have zz := z55 steps used d lo r
      have val := ps d (allSwaps m z swaps d zz (extra hs) used)
      exact bound.trans ((charge_le d.le h val (e55 zz hs)).trans (by decide))
  have e := remaining capacity a b c d
  by_cases hi : z ≤ 55
  · exact bound.trans ((charge_le e.le (p120 e).1 (p120 e).2 (c55 hi)).trans (by decide))
  cases hs : large with
  | false =>
    have lo := high' hi
    exact reg ((show 54 ≤ 55 by decide).trans lo) (binary55 capacity lo) hs
  | true => exact (hi (large55 used (extra hs) capacity)).elim

#print axioms holePrice
#print axioms swapPrice
#print axioms triple_price
#print axioms triple_swap_price
#print axioms low
#print axioms terminal
end IrvingLeather.GateArithmetic
