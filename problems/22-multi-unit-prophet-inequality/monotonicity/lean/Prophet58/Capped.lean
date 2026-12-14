import Prophet58.Density
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The expected capped count computed by exposing one Bernoulli draw
is the integral against the beta density, with the exact constants. -/

namespace Prophet58.Beta
noncomputable section
open MeasureTheory Set
open scoped Interval

def mass (k m : ℕ) := ∫ x in (0:ℝ)..1, dens k m x

theorem normalized (k m : ℕ) : norm k m * mass k m = 1 := by
  induction m with
  | zero =>
    rw [norm_zero]
    simpa only [mass,dens,pow_zero,mul_one] using unit_power k
  | succ m ih =>
    let g := fun x => ((k:ℝ)+m+2)*dens k (m+1) x
    let h := fun x => ((m:ℝ)+1)*dens k m x
    have cg : Continuous g := by unfold g dens; fun_prop
    have ch : Continuous h := by unfold h dens; fun_prop
    have eg := cg.intervalIntegrable (μ := volume) 0 1
    have eh := ch.intervalIntegrable (μ := volume) 0 1
    have t : (∫ x in (0:ℝ)..1, g x - h x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := dens (k+1) (m+1)) (fun x _ => mass_deriv k m x) (eg.sub eh)]
      simp [dens]
    rw [intervalIntegral.integral_sub eg eh] at t
    unfold g h at t
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at t
    have rel : ((k:ℝ)+m+2)*mass k (m+1) = ((m:ℝ)+1)*mass k m :=
      sub_eq_zero.mp t
    apply mul_left_cancel₀ (show (m:ℝ)+1 ≠ 0 by positivity)
    calc
      _ = (norm k (m+1)*(m+1:ℝ))*mass k (m+1) := by ring
      _ = norm k m * (((k:ℝ)+m+2)*mass k (m+1)) := by rw [coefficient]; ring
      _ = _ := by rw [rel]; linarith only [congrArg (fun a => ((m:ℝ)+1)*a) ih]

theorem correction_integral (k m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∫ x in (0:ℝ)..1, correction k m q x) = (1-q)*q*0^m := by
  have c : Continuous (correction k m q) := by unfold correction dens; fun_prop
  have il := c.intervalIntegrable (μ := volume) 0 q
  have ir := c.intervalIntegrable (μ := volume) q 1
  have dl : ∀ x ∈ [[(0:ℝ),q]],
      HasDerivAt (fun y => (y-q)*dens k m y*y) (correction k m q x) x := by
    intro x hx
    rw [uIcc_of_le hq] at hx
    exact correction_left k m q x hx.2
  have dr : ∀ x ∈ [[q,(1:ℝ)]],
      HasDerivAt (fun y => (y-q)*dens k m y*q) (correction k m q x) x := by
    intro x hx
    rw [uIcc_of_le hu] at hx
    exact correction_right k m q x hx.1
  rw [← intervalIntegral.integral_add_adjacent_intervals il ir,
    intervalIntegral.integral_eq_sub_of_hasDerivAt dl il,
    intervalIntegral.integral_eq_sub_of_hasDerivAt dr ir]
  simp only [dens,sub_self,zero_mul,mul_zero,one_pow,one_mul]
  ring

theorem raw_rec (k m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    ((k:ℝ)+m+2)*raw k m q =
     q*mass k m + q*k*raw (k-1) m q +
     (1-q)*((m:ℝ)*raw k (m-1) q+q*0^m) := by
  let p := fun x => ((k:ℝ)+m+2)*(dens k m x*min x q)
  let l := fun x => (q*k)*(dens (k-1) m x*min x q)
  let r := fun x => ((1-q)*m)*(dens k (m-1) x*min x q)
  let z := fun x => q*dens k m x
  have hp : Continuous p := by unfold p dens; fun_prop
  have hl : Continuous l := by unfold l dens; fun_prop
  have hr : Continuous r := by unfold r dens; fun_prop
  have hz : Continuous z := by unfold z dens; fun_prop
  have i := hp.intervalIntegrable (μ := volume) 0 1
  have j := hl.intervalIntegrable (μ := volume) 0 1
  have u := hr.intervalIntegrable (μ := volume) 0 1
  have v := hz.intervalIntegrable (μ := volume) 0 1
  have he : correction k m q = fun x => p x - l x - r x - z x := by
    funext x
    dsimp only [p,l,r,z,correction]
    ring
  have a := correction_integral k m hq hu
  rw [he,intervalIntegral.integral_sub ((i.sub j).sub u) v,
    intervalIntegral.integral_sub (i.sub j) u,intervalIntegral.integral_sub i j] at a
  unfold p l r z at a
  simp only [intervalIntegral.integral_const_mul] at a
  unfold raw mass
  unfold dens at a ⊢
  linarith only [a]

/-- Expose one of n independent Bernoulli trials, taking at most k successes. -/
def capped (q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, k+1 => q*(1+capped q n k)+(1-q)*capped q n (k+1)

theorem enough (q : ℝ) (n k : ℕ) (hn : n ≤ k) :
    capped q n k = n*q := by
  induction n generalizing k with
  | zero => simp [capped]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [capped,ih k (by omega),ih (k+1) (by omega),Nat.cast_succ]
      ring

theorem benchmark (k m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    capped q (k+m+2) (k+1) = ((k:ℝ)+m+2)*norm k m*raw k m q := by
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    induction m using Nat.strong_induction_on with
    | h m im =>
      have left : capped q (k+m+1) k = norm k m*k*raw (k-1) m q := by
        cases k with
        | zero => simp [capped]
        | succ k =>
          rw [Nat.succ_sub_one,show k+1+m+1=k+m+2 by omega,
            ih k (by omega) m,Nat.cast_succ,left_coeff]
      have right : capped q (k+m+1) (k+1) =
          norm k m * (m*raw k (m-1) q+q*0^m) := by
        cases m with
        | zero =>
          rw [enough q _ _ (by omega)]
          simp [norm_zero]
        | succ m =>
          rw [Nat.succ_sub_one,show k+(m+1)+1=k+m+2 by omega,im m (by omega),
            zero_pow (Nat.succ_ne_zero _),mul_zero,add_zero,Nat.cast_succ,
            ← mul_assoc,coefficient]
      rw [capped,left,right]
      have a := congrArg (fun v => norm k m*v) (raw_rec k m hq hu)
      have b := congrArg (fun v => q*v) (normalized k m)
      dsimp at a b
      linarith only [a,b]

/-- The exact right-hand side of the shorter target coverage is expressed
entirely in terms of the longer beta density and an independent multiplier. -/
theorem split_benchmark (k m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    capped q (k+m+2) (k+1) =
      ((k:ℝ)+m+3) * (norm k (m+1) * (m+1:ℝ)) * splitIntegral k m q := by
  rw [beta_layer,benchmark k m hq hu]

end
end Prophet58.Beta
