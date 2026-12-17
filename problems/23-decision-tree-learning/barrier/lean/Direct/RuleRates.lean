import Direct.PrimeMass

/-! Price arithmetic for both the first local cover and its improvements. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

open Price

/-- A uniform allowance for the extra literal costs and for each
unordered pair. The actual costs are discounted by the interior pins. -/
structure Rates (d : ℕ) (q : ℝ) (u : ℕ → ℝ) (A C : ℝ) : Prop where
  big : 3 ≤ d
  pos : 0 < q
  nn : ∀ k, 0 ≤ u k
  lit : p d ≤ A
  first : ∀ k, k < d → p k * u k ≤ A
  both : u 1 ≤ A
  cp : 0 ≤ C
  last : ∀ z : ℝ, z ≤ p (d+1) → z ≤ 1/2-p d → z ≤ C
  pair : ∀ k, k < d → ∀ z : ℝ, z ≤ p (k+1) → z ≤ 1/2-p d → z * u k ≤ C
  bound : (d:ℝ)*(1+A) + ((d:ℝ)*((d:ℝ)-1)/2)*C/q ≤ q

variable {d k j : ℕ} {q u v : ℝ}

theorem rate_mono (h : k ≤ j) : (k:ℝ)*p k ≤ (j:ℝ)*p j := by
  unfold p
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (den_pos k) (den_pos j)]
  have le : (k:ℝ) ≤ j := by exact_mod_cast h
  have m : (16:ℝ) ≤ den k := by exact_mod_cast (le_max_left 16 (6*k+1))
  have n : 6*(k:ℝ)+1 ≤ den k := by exact_mod_cast (le_max_right 16 (6*k+1))
  rcases max_choice 16 (6*j+1) with eq|eq
  · rw [show den j = 16 from eq]
    push_cast
    linarith only [le,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg j)]
  rw [show den j = 6*j+1 from eq]
  push_cast
  linarith only [le,mul_le_mul_of_nonneg_left n (Nat.cast_nonneg j)]

theorem rate_shift (h : k ≤ j) : (k:ℝ)*p (k+1) ≤ (j:ℝ)*p (j+1) := by
  have v := rate_mono (Nat.succ_le_succ h)
  have f := falling (Nat.succ_le_succ h)
  simp only [Nat.cast_succ] at v
  linarith only [v,f]

theorem big_rate (g : 3 ≤ k) : p k = 8/(6*(k:ℝ)+1) := by
  unfold p den
  rw [max_eq_right (by omega : 16 ≤ 6*k+1)]
  push_cast
  rfl

theorem rough (g : 3 ≤ d) (room : (d:ℝ)+4 ≤ q) :
    Rates d q (fun k => 2*(k:ℝ)/q) (8/(3*(d:ℝ))) (8/(3*(d:ℝ))) := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have qp : 0 < q := by linarith
  have le : (d:ℝ) ≤ q := by linarith
  have pd : 0 < 3*(d:ℝ) := by positivity
  have e : ∀ k, p k * (2*(k:ℝ)/q) ≤ 8/(3*(d:ℝ)) := by
    intro k
    rw [← mul_div_assoc,div_le_div_iff₀ qp pd]
    linarith only [mul_le_mul_of_nonneg_right (limit k) dp.le,le]
  have last : p d ≤ 8/(3*(d:ℝ)) := by
    rw [le_div_iff₀ pd]
    linarith only [limit d]
  refine ⟨g,qp,fun k => by positivity,last,fun k _ => e k,?_,by positivity,?_,?_,?_⟩
  · push_cast
    rw [div_le_div_iff₀ qp pd]
    linarith
  · intro z h _
    exact h.trans ((falling (Nat.le_succ d)).trans last)
  · intro k _ z h _
    exact (mul_le_mul_of_nonneg_right (h.trans (falling (Nat.le_succ k)))
      (by positivity)).trans (e k)
  have fee : (d:ℝ)*(8/(3*d)) = 8/3 := by field_simp; ring
  have ratio : (d:ℝ)*(d-1)/2 * (8/(3*d))/q ≤ 4/3 := by
    rw [div_le_iff₀ qp]
    linarith only [congrArg (fun x : ℝ => x*((d:ℝ)-1)) fee,le]
  linarith only [fee,ratio,room]

def pairFee (d : ℕ) := min (p d) (1/2-p d)

theorem margin (g : 3 ≤ d) :
    (d:ℝ)*p (d-1) + (d:ℝ)*(d-1)/2*pairFee d/((d:ℝ)+2) ≤ 2 := by
  by_cases sm : d ≤ 4
  · rcases (show d = 3 ∨ d = 4 by omega) with rfl|rfl <;>
      norm_num [pairFee,p,den,min_def,max_def]
  have large : 5 ≤ d := by omega
  have h : 5 ≤ (d:ℝ) := by exact_mod_cast large
  have dp : (0:ℝ) < d := by linarith
  have fee : pairFee d ≤ p d := min_le_left _ _
  have cmp := mul_le_mul_of_nonneg_left fee
    (show 0 ≤ (d:ℝ)*(d-1)/2 by
      have : 0 ≤ (d:ℝ)-1 := by linarith
      positivity)
  refine le_trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right cmp
    (by positivity : (0:ℝ) ≤ d+2))) ?_
  rw [big_rate (show 3 ≤ d-1 by omega),big_rate g,Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_one]
  have pos : 0 < 6*((d:ℝ)-1)+1 := by linarith
  have base : 0 ≤ 36*(d:ℝ)^2-142*d-20 := by nlinarith
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [base]

theorem fine (g : 3 ≤ d) (room : (d:ℝ)+2 ≤ q) :
    Rates d q (fun k => (k:ℝ)/((d:ℝ)-1)) (p (d-1)) (pairFee d) := by
  have dp : (3:ℝ) ≤ d := by exact_mod_cast g
  have qp : 0 < q := by linarith
  have dm : (0:ℝ) < d-1 := by linarith
  have low : 0 ≤ pairFee d := le_min (Price.pos _).le (sub_nonneg.mpr (le_half _))
  have eq : ((d-1 : ℕ):ℝ) = d-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  refine ⟨g,qp,fun k => div_nonneg (Nat.cast_nonneg k) dm.le,
    falling (Nat.sub_le _ _),?_,?_,low,?_,?_,?_⟩
  · intro k h
    have r := rate_mono (show k ≤ d-1 by omega)
    rw [eq] at r
    rw [← mul_div_assoc,div_le_iff₀ dm]
    linarith only [r]
  · have hi := full (show 2 ≤ d-1 by omega)
    rw [eq] at hi
    rw [Nat.cast_one,div_le_iff₀ dm]
    linarith only [hi]
  · intro z h h'
    exact le_min (h.trans (falling (Nat.le_succ d))) h'
  · intro k h z a b
    apply le_min
    · have r := rate_shift (show k ≤ d-1 by omega)
      rw [eq,Nat.sub_add_cancel (by omega)] at r
      rw [← mul_div_assoc,div_le_iff₀ dm]
      linarith only [r,mul_le_mul_of_nonneg_right a (Nat.cast_nonneg k)]
    have le : (k:ℝ) ≤ d-1 := eq ▸ (show (k:ℝ) ≤ ((d-1 : ℕ):ℝ) by
      exact_mod_cast (show k ≤ d-1 by omega))
    have nn := div_nonneg (Nat.cast_nonneg (α := ℝ) k) dm.le
    exact (mul_le_mul_of_nonneg_right b nn).trans (mul_le_of_le_one_right
      (sub_nonneg.mpr (le_half _)) ((div_le_one dm).mpr le))
  have rate := margin g
  have nonneg : 0 ≤ (d:ℝ)*(d-1)/2*pairFee d :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) dm.le) (by norm_num)) low
  have scale := div_le_div_of_nonneg_left nonneg
    (by linarith : (0:ℝ) < d+2) room
  linarith only [rate,scale,room]

end Direct.Primes.Flow
