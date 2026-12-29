import SupportPeak

/-! The wall procedure is written with a counter equal to the original
side length. No positive denominator chain lasts longer than twice the
binary length of that side. This is an arithmetic step bound, independent
of the wall, the second side and the two replacement lengths. -/

namespace PalletLoading.Support
namespace Peak

/-- The Euclidean remainder sequence reaches zero within d steps.
The first numerator may be negative. -/
def Stops : ℕ → ℤ → ℤ → Prop
  | 0, n, _ => n=0
  | d+1, n, p => n=0 ∨ Stops d (p%n) n

variable {n p : ℤ} {d : ℕ}

private theorem half {r : ℤ} (hr : 0<r) (small : r<n) : 2*(n%r)<n := by
  by_cases low : 2*r≤n
  · have := Int.emod_lt_of_pos n hr
    omega
  · rw [← Int.emod_sub_cancel n r,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem stops_bits (k : ℕ) (hn : 0≤n) (bound : n<2^k) : Stops (2*k) n p := by
  induction k generalizing n p with
  | zero =>
    rw [pow_zero] at bound
    change n=0
    omega
  | succ k ih =>
    rw [pow_succ] at bound
    rw [show 2*(k+1)=2*k+1+1 by omega,Stops]
    by_cases nz : n=0
    · exact Or.inl nz
    right
    rw [Stops]
    by_cases rz : p%n=0
    · exact Or.inl rz
    have r := Int.emod_nonneg p nz
    have h := half (show 0<p%n by omega) (Int.emod_lt_of_pos p (by omega : 0<n))
    exact Or.inr (ih (Int.emod_nonneg n rz) (by omega))

private theorem stops_linear (hn : 0≤n) (bound : n≤d) : Stops d n p := by
  induction d generalizing n p with
  | zero => exact show n=0 by omega
  | succ d ih =>
    rw [Stops]
    by_cases z : n=0
    · exact Or.inl z
    have h := Int.emod_lt_of_pos p (by omega : 0<n)
    exact Or.inr (ih (Int.emod_nonneg p z) (by omega))

/-- Once the remainder sequence ends, every extra unit of counter
has no effect, for any intercept, range or coefficients. -/
theorem stable {e f : ℕ} (done : Stops d n p) (hn : 0<n)
    (he : d≤e) (hf : d≤f) (U t α β : ℤ) :
    evaluate e U n p t α β = evaluate f U n p t α β := by
  induction d generalizing e f U n p t α β with
  | zero =>
    change n=0 at done
    omega
  | succ d ih =>
    rw [Stops] at done
    have next := done.resolve_left hn.ne'
    cases e with
    | zero => omega
    | succ e =>
      cases f with
      | zero => omega
      | succ f =>
        by_cases z : p%n=0
        · have y := Int.ediv_eq_zero_of_lt (Int.emod_nonneg t hn.ne') (Int.emod_lt_of_pos t hn)
          simp only [evaluate,z,zero_mul,zero_add,y,lt_self_iff_false,if_false]
        · have r := Int.emod_nonneg p hn.ne'
          have recEq := ih (e:=e) (f:=f) next (by omega) (by omega) (by omega)
          simp only [evaluate,recEq]

end Peak

/-- The Euclidean evaluator agrees with a version using only twice
the number of input bits in the original positive side a. -/
theorem wall_bits {a : ℕ} (ha : 0<a) (W b c d : ℕ) :
    wall W a b c d =
      (Peak.evaluate (2*(a.log2+1)) (W/b : ℕ) a (-(b:ℤ)) W d c).toNat := by
  have bound : a < 2^(a.log2+1) := (Nat.log2_lt ha.ne').mp (by omega)
  have start : (0:ℤ)<a := by omega
  have lin : Peak.Stops a a (-(b:ℤ)) := Peak.stops_linear start.le le_rfl
  have bits : Peak.Stops (2*(a.log2+1)) a (-(b:ℤ)) :=
    Peak.stops_bits _ start.le (by exact_mod_cast bound)
  let e := a+2*(a.log2+1)
  unfold wall
  apply congrArg Int.toNat
  exact (Peak.stable (f:=e) lin start le_rfl (by omega) _ _ _ _).trans
    (Peak.stable bits start (by omega) le_rfl _ _ _ _)

#print axioms Peak.stops_bits
#print axioms Peak.stable
#print axioms wall_bits
end PalletLoading.Support
