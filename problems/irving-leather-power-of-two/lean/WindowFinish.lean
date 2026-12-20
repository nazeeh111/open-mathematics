import GateArithmetic

/-! Integer implications for the table in the nested windows paper.
The linear inequality certificates and their combinatorial applications
are external. All their numerical inputs to the last deduction are
displayed in the hypotheses below. -/
namespace IrvingLeather.WindowFinish
open IrvingLeather.GateArithmetic
set_option maxHeartbeats 1300000

theorem row115 (u v : ℕ)
    (pairs : 4*u+748 ≤ 84*115+2865)
    (triples : 3003 * (scale*v + 46936921249267078016) ≤
      8525989452385463236670288) :
    u ≤ 2944 ∧ v ≤ 27922 := by
  unfold scale at triples
  omega

theorem row116 (u v : ℕ)
    (pairs : 4*u+748 ≤ 84*116+2893)
    (triples : 3003 * (scale*v + 46282789921461037184) ≤
      8603992428408244958454160) :
    u ≤ 2972 ∧ v ≤ 28188 := by
  unfold scale at triples
  omega

theorem row117 (u v : ℕ)
    (pairs : 4*u+748 ≤ 84*117+2933)
    (triples : 1001 * (scale*v + 46006694788346054272) ≤
      2893998468143675560079344) :
    u ≤ 3003 ∧ v ≤ 28451 := by
  unfold scale at triples
  omega

theorem row118 (u v : ℕ)
    (pairs : 4*u+795 ≤ 84*118+2973)
    (triples : 273 * (scale*v + 45617080776847657984) ≤
      792690738437487727671944) :
    u ≤ 3022 ∧ v ≤ 28580 := by
  unfold scale at triples
  omega

theorem row119 (u v : ℕ)
    (pairs : 4*u+845 ≤ 84*119+3014)
    (triples : 3003 * (scale*v + 47652529483099346176) ≤
      8743085448301759684397152) :
    u ≤ 3041 ∧ v ≤ 28637 := by
  unfold scale at triples
  omega

theorem row119s (u v : ℕ)
    (pairs : 4*u+845 ≤ 84*119+3000)
    (triples : 3003 * (scale*v + 52204661568051983872 + 4607788977924151096) ≤
      8743085448301759684397152) :
    u ≤ 3037 ∧ v ≤ 28546 := by
  unfold scale at triples
  omega

theorem row120s (u v : ℕ)
    (pairs : 4*u+944 ≤ 84*120+3040)
    (triples : 3003 * (scale*v + 51103663157690071040) ≤
      8707133278939732275368780) :
    u ≤ 3044 ∧ v ≤ 28483 := by
  unfold scale at triples
  omega

private theorem z53 {m z swaps : ℕ} (steps : z = 0 ∨ 8 + 2*z ≤ swaps)
    (used : swaps ≤ m) (cap : m ≤ 115) : z ≤ 53 := by omega

private theorem exactly116 {m : ℕ} (a : ¬ m ≤ 114) (b : m ≠ 115) (c : m ≤ 116) :
    m = 116 := by omega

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

/-- Assemble the eight cases. With no full cut use z = f = 0 and
large = false. For a nonempty chain, large records a step changing
at least three swaps. -/
theorem terminal (m z u v f swaps J : ℕ) (large : Bool)
    (capacity : m ≤ 120)
    (used : swaps ≤ m)
    (steps : z = 0 ∨ 8 + 2*z ≤ swaps)
    (extra : large = true → 8 + 2*z + 1 ≤ swaps)
    (binary : large = false → 54 ≤ z → m ≤ 8+2*z+3 → J ≤ 195472 + 7*14432)
    (p114 : m ≤ 114 → u ≤ 2943 ∧ v ≤ 28454)
    (p115 : m = 115 → u ≤ 2944 ∧ v ≤ 27922)
    (p116 : m = 116 → u ≤ 2972 ∧ v ≤ 28188)
    (p117 : m = 117 → u ≤ 3003 ∧ v ≤ 28451)
    (p118 : m = 118 → u ≤ 3022 ∧ v ≤ 28580)
    (p119 : m = 119 → u ≤ 3041 ∧ v ≤ 28637)
    (p120 : m = 120 → u ≤ 3044 ∧ v ≤ 28483)
    (ps : m = 119 → swaps = m → u ≤ 3037 ∧ v ≤ 28546)
    (c53 : z ≤ 53 → f ≤ 1547)
    (c54 : z ≤ 54 → f ≤ 1588)
    (c55 : z ≤ 55 → f ≤ 1638)
    (e54 : z = 54 → large = true → f ≤ 1583)
    (e55 : z = 55 → large = true → f ≤ 1613)
    (bound : J ≤ charge m u v f) : J ≤ 434560 := by
  have reg (lo : 54 ≤ z) (hi : m ≤ 8+2*z+3) (h : large = false) :
      J ≤ 434560 := (binary h lo hi).trans (by decide)
  by_cases r : m ≤ 114
  · have g := z53 steps used (r.trans (by decide))
    exact bound.trans ((charge_le r (p114 r).1 (p114 r).2 (c53 g)).trans (by decide))
  by_cases s : m = 115
  · have g := z53 steps used s.le
    exact bound.trans ((charge_le s.le (p115 s).1 (p115 s).2 (c53 g)).trans (by decide))
  by_cases a : m ≤ 116
  · have g := z54 steps used (a.trans (by decide))
    have h := p116 (exactly116 r s a)
    exact bound.trans ((charge_le a h.1 h.2 (c54 g)).trans (by decide))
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
      exact bound.trans ((charge_le d.le val.1 val.2 (e55 zz hs)).trans (by decide))
  have e := remaining capacity a b c d
  by_cases hi : z ≤ 55
  · exact bound.trans ((charge_le e.le (p120 e).1 (p120 e).2 (c55 hi)).trans (by decide))
  cases hs : large with
  | false =>
    have lo := high' hi
    exact reg ((show 54 ≤ 55 by decide).trans lo) (binary55 capacity lo) hs
  | true => exact (hi (large55 used (extra hs) capacity)).elim

#print axioms row115
#print axioms row116
#print axioms row117
#print axioms row118
#print axioms row119
#print axioms row119s
#print axioms row120s
#print axioms terminal
end IrvingLeather.WindowFinish
