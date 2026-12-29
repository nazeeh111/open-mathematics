import SampleEndpoints
import SampleOriginal
import SampleExtend

/-! Finite integer tests for the two adjacent entries.
This version includes every fraction in a bounded rectangle.
It provides a direct finite characterization. It does not rely on
a hull algorithm to thin that rectangle to the efficient list.
-/

namespace PalletLoading.Support.Sampling
open AxisChange

variable {W H u v k l m z p c e i j : ℕ} {x : ℝ}

/-- The numerator s and denominator d of each critical ratio satisfy
s ≤ ⌊H/u⌋+1 and 1 ≤ d ≤ ⌊H/v⌋. -/
def FiniteUpper (H u v l p c : ℕ) : Prop :=
  ∀ m z : ℕ, 0<m → m≤H/v → z≤H/u+1 → c*m+l*z≤p*wall H u v m z

theorem finite_upper (hu : 0<u) (hv : 0<v) (fits : v≤H) (cap : l≤p*(H/v)) :
    Upper H u v l p c ↔ FiniteUpper H u v l p c := by
  constructor
  · exact fun h _ _ hm _ _ => h.integral hm ((wall_le_iff hu hv).mp le_rfl)
  · intro f w q t hw _ _ s
    by_contra bad
    obtain ⟨m,z,hm,mh,zh,_,fail⟩ :=
      endpoint_failure (A:=(c:ℝ)) (B:=(l:ℝ)) (C:=(p:ℝ)) hu hv fits hw s
        (Nat.cast_nonneg _) (Or.inr (by exact_mod_cast cap)) (not_le.mp bad)
    exact (not_le.mpr fail) (by exact_mod_cast f m z hm mh zh)

/-- A row of the first-interval test after clearing the denominator.
Since e ≥ c, the difference e-c is ordinary integer subtraction. -/
def Row (W u v k c e m z : ℕ) : Prop :=
  k*z+(W/u)*(e-c)*m ≤ c*m+(e-c)*wall W u v m z

/-- Exactly two integer heights. Each constraint is linear in the
orientation counts and the heights once the test ratio is fixed. -/
def FiniteFirst (W H u v k l c e : ℕ) : Prop :=
  c+H/u≤e ∧ FiniteUpper H u v l (W/u) c ∧ FiniteUpper H u v l (W/u+1) e ∧
    ∀ m z : ℕ, 0<m → m≤W/v → z≤W/u+1 →
      wall W u v m z ≤ (W/u+1)*m → Row W u v k c e m z

private theorem row_of_first (hu : 0<u) (hv : 0<v)
    (f : First W H u v k l c e) (le : c≤e) (hm : 0<m)
    (hi : wall W u v m z ≤ (W/u+1)*m) : Row W u v k c e m z := by
  let P := W/u
  let L := wall W u v m z
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have fit : FitsInto W u v L m z := (wall_le_iff hu hv).mp le_rfl
  have lo : P*m≤L := by simpa using fit P 0 (by simpa [P] using Nat.div_mul_le_self W u)
  let t := (L:ℝ)/m-P
  have low : 0≤t := sub_nonneg.mpr ((le_div_iff₀ mp).mpr (by exact_mod_cast lo))
  have high : t≤1 := by
    have b : (L:ℝ)/m≤(P:ℝ)+1 := (div_le_iff₀ mp).mpr (by exact_mod_cast hi)
    unfold t
    linarith
  have s : Supports W u v ((z:ℝ)/m) ((P:ℝ)+t) := by
    intro i j a
    have g : (i:ℝ)*m+j*(z:ℝ) ≤ (L:ℝ) := by exact_mod_cast fit i j a
    rw [show (P:ℝ)+t=(L:ℝ)/m by unfold t; ring]
    apply le_of_mul_le_mul_right _ mp
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ mp.ne',div_mul_cancel₀ _ mp.ne']
    exact g
  have demand := f.along _ t (div_nonneg (Nat.cast_nonneg _) mp.le) low high s
  have h := mul_le_mul_of_nonneg_right demand mp.le
  rw [mul_assoc,div_mul_cancel₀ _ mp.ne'] at h
  have time : t*m = (L:ℝ)-(P:ℝ)*m := by
    unfold t
    rw [sub_mul,div_mul_cancel₀ _ mp.ne']
  have g : (k:ℝ)*z+(P:ℝ)*((e-c:ℕ):ℝ)*m ≤ (c:ℝ)*m+((e-c:ℕ):ℝ)*L := by
    rw [Nat.cast_sub le]
    linarith only [h,congrArg (fun x : ℝ => x*c) time,congrArg (fun x : ℝ => x*e) time]
  unfold Row
  exact_mod_cast g

theorem finite_first (hu : 0<u) (hv : 0<v) (fw : v≤W) (fh : v≤H)
    (cap : l≤W/u*(H/v)) :
    FiniteFirst W H u v k l c e ↔ c+H/u≤e ∧ First W H u v k l c e := by
  have cap' : l≤(W/u+1)*(H/v) := cap.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [FiniteFirst,← finite_upper hu hv fh cap,← finite_upper hu hv fh cap']
  constructor
  · rintro ⟨step,a,b,h⟩
    refine ⟨step,a,b,?_⟩
    intro x t hx _ ht s
    have le : c≤e := (Nat.le_add_right c (H/u)).trans step
    apply le_of_not_gt
    intro bad
    let d := ((e-c:ℕ):ℝ)
    let P := ((W/u:ℕ):ℝ)
    have fail : d*(P+t) < (P*d-c)+k*x := by
      unfold d P
      rw [Nat.cast_sub le]
      linarith only [bad]
    have small : P+t≤P+1 := by linarith
    obtain ⟨m,z,hm,mr,zh,endpt,violation⟩ := endpoint_failure hu hv fw hx s
      (show 0≤d from Nat.cast_nonneg _) (Or.inl small) fail
    have valid := h m z hm mr zh (endpt small)
    unfold Row at valid
    have v : (k:ℝ)*z+P*d*m≤(c:ℝ)*m+d*wall W u v m z := by
      unfold P d
      exact_mod_cast valid
    linarith only [violation,v]
  · rintro ⟨step,f⟩
    exact ⟨step,f.left,f.right,fun _ _ hm _ _ h => row_of_first hu hv f ((Nat.le_add_right c (H/u)).trans step) hm h⟩

/-- For a chosen axis with sufficient slope, unbounded real tables
exist exactly when two integers pass the bounded integral tests. -/
theorem finite_entries (hu : 0<u) (hv : 0<v) (fw : v≤W) (fh : v≤H)
    (cap : l≤W/u*(H/v)) (X : Crossing W u v i j x) (slope : k≤H/u*j) :
    RealTable W H u v k l ↔ ∃ c e, FiniteFirst W H u v k l c e := by
  rw [two_entries hu X slope]
  exact exists_congr fun _ => exists_congr fun _ => (finite_first hu hv fw fh cap).symm

#print axioms finite_upper
#print axioms finite_first
#print axioms finite_entries
end PalletLoading.Support.Sampling
