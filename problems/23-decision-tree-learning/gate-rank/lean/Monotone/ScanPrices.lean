import Mathlib.Tactic.FieldSimp
import Monotone.PriceScan

/-! Charges for the scans. Row names survive until a zero kills them.
The hypotheses on time are independent of a particular implementation. -/
namespace CubeTree.ScanPrices
open Finset
variable {I J : Type}

def qualifies (R : J → Finset I) (W : J → ℚ) (B T : ℚ)
    (alive : J → Prop) (v : J) :=
  alive v ∧ W v < T ∧ ∀ i ∈ R v, ∃ m, alive m ∧ i ∈ R m ∧ B*W v < W m

/-- For each name j in P a failed attempt cost u j and killed the
more expensive row j. If v were covered entirely by more expensive
attempts, v would qualify just before the first such failure. -/
theorem earliest (R : J → Finset I) (W u : J → ℚ) (B T : ℚ)
    (alive : ℕ → J → Prop) (P : Finset J) (time : J → ℕ)
    (v : J) (pos : 0 ≤ B) (small : ∀ j ∈ P, u j < T)
    (heavy : ∀ j ∈ P, B*u j < W j)
    (still : ∀ j ∈ P, ∀ t, t ≤ time j → alive t j)
    (covered : ∀ t, (∀ i ∈ R v, ∃ m, alive t m ∧ i ∈ R m) → alive t v)
    (least : ∀ j ∈ P, qualifies R W B T (alive (time j)) v → u j ≤ W v)
    (nonempty : (R v).Nonempty) :
    ∃ i ∈ R v, ∀ j ∈ P, i ∈ R j → u j ≤ W v := by
  by_contra! bad
  let L := P.filter fun j => W v < u j
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨m,hm,_,more⟩ := bad i hi
  have some : L.Nonempty := ⟨m,mem_filter.mpr ⟨hm,more⟩⟩
  obtain ⟨j,hj,first⟩ := exists_min_image L time some
  obtain ⟨jp,pr⟩ := mem_filter.mp hj
  have h : ∀ x ∈ R v, ∃ k, alive (time j) k ∧ x ∈ R k ∧ B*W v < W k := by
    intro x hx
    obtain ⟨k,hk,kin,e⟩ := bad x hx
    have live := still k hk _ (first k (mem_filter.mpr ⟨hk,e⟩))
    exact ⟨k,live,kin,(mul_le_mul_of_nonneg_left e.le pos).trans_lt (heavy k hk)⟩
  refine (not_le.mpr pr) (least j jp ⟨covered _ ?_, pr.trans (small j jp), h⟩)
  intro x hx
  obtain ⟨k,live,kin,_⟩ := h x hx
  exact ⟨k,live,kin⟩

/-- The residual score has a cap. No coverage violation is possible
on a dead row either, since its killing zero is in no live row. -/
theorem stopped (R : J → Finset I) (W : J → ℚ) (B T : ℚ)
    (alive : J → Prop) (v : J) (pos : 0 < B)
    (covered : (∀ i ∈ R v, ∃ m, alive m ∧ i ∈ R m) → alive v)
    (none : ¬qualifies R W B T alive v) (nonempty : (R v).Nonempty) :
    ∃ i ∈ R v, ∀ m, alive m → i ∈ R m → min T (W m/B) ≤ W v := by
  by_contra! bad
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨_,_,_,e⟩ := bad i hi
  refine none ⟨covered ?_,(lt_min_iff.mp e).1,?_⟩
  · intro x hx
    obtain ⟨m,hm,gem,_⟩ := bad x hx
    exact ⟨m,hm,gem⟩
  intro x hx
  obtain ⟨m,hm,gem,wider⟩ := bad x hx
  have pay := (lt_div_iff₀ pos).mp (lt_min_iff.mp wider).2
  exact ⟨m,hm,gem,by rwa [mul_comm]⟩

theorem deletion {D S R : ℚ} (pos : 1 ≤ D)
    (select : (1/(2*D^3))*S ≤ D*R + (1/(2*D^3))^2*(D^3*S)) :
    S ≤ 4*D^4*R := by
  have h : 0 < D := by linarith
  have pos3 : 0 < 2*D^3 := by exact mul_pos (by norm_num) (pow_pos h _)
  field_simp at select
  have e := (div_le_div_iff₀ pos3 (pow_pos pos3 2)).mp select
  apply le_of_mul_le_mul_left _ (pow_pos h 6)
  linarith only [e]

theorem dual {D S R U : ℚ} (pos : 1 ≤ D)
    (del : S ≤ 4*D^4*R) (paid : U ≤ D*S) : U ≤ 4*D^5*R := by
  linarith [mul_le_mul_of_nonneg_left del (show 0 ≤ D by linarith)]

/-- d is the ratio N/q, and B=d². -/
theorem failed {d D U C R : ℚ} (pos : 1 ≤ d)
    (select : (1/d)*(d^2*U) ≤ D*R + (1/d)^2*(D^2*d^2*C*R)) :
    U ≤ (D + D^2*C)*R/d := by
  have h : 0 < d := by linarith
  field_simp at select
  have e := (div_le_div_iff₀ h (pow_pos h 2)).mp select
  apply (le_div_iff₀ h).mpr
  apply le_of_mul_le_mul_left _ (pow_pos h 3)
  linarith only [e]

theorem scan {d D U C R X : ℚ} (pos : 1 ≤ d) (ok : 0 ≤ R)
    (full : U ≤ (D + D^2*C)*R/d) (last : X ≤ R/d^2) :
    U+X ≤ (1+D+D^2*C)*R/d := by
  have h : 0 < d := by linarith
  have e : X ≤ R/d := last.trans (div_le_div_of_nonneg_left ok h (by nlinarith))
  exact (add_le_add full e).trans_eq (by ring)

theorem residual {C R B T H L : ℚ} (pos : 0 < B) (cap : 0 < T)
    (cheap : 0 ≤ L) (big : 0 ≤ H)
    (budget : L/B + H*T ≤ C*R) : L ≤ B*C*R ∧ H ≤ C*R/T := by
  have l := div_nonneg cheap pos.le
  have h := mul_nonneg big cap.le
  exact ⟨by linarith [(div_le_iff₀ pos).mp (show L/B ≤ C*R by linarith)],
    (le_div_iff₀ cap).mpr (by linarith)⟩

end CubeTree.ScanPrices
