import Direct.WeakAverage

/-! Signed inner product on the image of a finite affine map. -/

open Finset Direct.Coding
open scoped Classical
noncomputable section
namespace Direct.Weak
set_option maxHeartbeats 1900000

open Direct.Parity (sign sign_add sign_sum)
variable {t : ℕ}

def dot (u y : Block t) := ∑ i, term (u i) (y i)

theorem dot_add (u x y : Block t) : dot u (x+y) = dot u x + dot u y := by
  have h (i : Fin t) : term (u i) ((x+y) i) = term (u i) (x i) + term (u i) (y i) := by
    simp only [Pi.add_apply,term,Prod.fst_add,Prod.snd_add]; ring
  simp only [dot,h,sum_add_distrib]

theorem dot_left (u v y : Block t) : dot (u+v) y = dot u y + dot v y := by
  have h (i : Fin t) : term ((u+v) i) (y i) = term (u i) (y i) + term (v i) (y i) := by
    simp only [Pi.add_apply,term,Prod.fst_add,Prod.snd_add]; ring
  simp only [dot,h,sum_add_distrib]

theorem pair_split (f : Pair → ℤ) :
    ∑ x, f x = f (0,0) + f (0,1) + f (1,0) + f (1,1) := by
  have both : (univ : Finset Bit) = {0,1} := by decide
  rw [Fintype.sum_prod_type,both]
  simp [show (0:Bit) ≠ 1 by decide,add_assoc]

theorem pair_dual (v : Pair) :
    ∑ u : Pair, sign (quad u + term u v) = 2 * sign (quad v) := by
  rw [pair_split]
  revert v
  decide

theorem pair_ortho (v : Pair) :
    ∑ u : Pair, sign (term u v) = if v = 0 then 4 else 0 := by
  rw [pair_split]
  revert v
  decide

theorem dual_ip (v : Block t) :
    ∑ u : Block t, sign (ip u + dot u v) = 2^t * sign (ip v) := by
  have e (u : Block t) : sign (ip u + dot u v) =
      ∏ i, sign (quad (u i) + term (u i) (v i)) := by
    rw [ip,dot,← sum_add_distrib,sign_sum]
  simp_rw [e]
  rw [← Fintype.prod_sum (fun (i : Fin t) (p : Pair) => sign (quad p + term p (v i)))]
  simp only [pair_dual,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,ip,sign_sum]

theorem raw_ortho (v : Block t) :
    ∑ u : Block t, sign (dot u v) = if v = 0 then 4^t else 0 := by
  simp only [dot,sign_sum]
  rw [← Fintype.prod_sum (fun (i : Fin t) (p : Pair) => sign (term p (v i)))]
  simp only [pair_ortho,Fintype.prod_ite_zero,prod_const,card_univ,Fintype.card_fin,funext_iff,
    Pi.zero_apply]

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]

omit [Module Bit V] in
/-- Translated correlations need only the nonnegativity of the homogeneous sum. -/
theorem hom_nonneg (A : V → Bit) (ha : ∀ x y, A (x+y) = A x + A y) :
    0 ≤ ∑ x, sign (A x) := by
  by_cases h : ∀ x, A x = 0
  · simp [h,sign]
  obtain ⟨y,hy⟩ := not_forall.mp h
  have shift := Equiv.sum_comp (Equiv.addRight y) (fun x => sign (A x))
  have e : sign (A y) = -1 := if_neg hy
  simp only [Equiv.coe_addRight,ha,sign_add,e,mul_neg_one,sum_neg_distrib] at shift
  omega

def value (f : V →ₗ[Bit] Block t) (a : V →ₗ[Bit] Bit) (b : Block t) (d : Bit) :=
  ∑ x, sign (ip (b + f x) + (d + a x))

def spectral (f : V →ₗ[Bit] Block t) (a : V →ₗ[Bit] Bit) (u : Block t) :=
  ∑ x, sign (dot u (f x) + a x)

theorem dual_value (f : V →ₗ[Bit] Block t) (a : V →ₗ[Bit] Bit) (b : Block t) (d : Bit) :
    (2:ℤ)^t * value f a b d =
      ∑ u, sign (ip u + dot u b + d) * spectral f a u := by
  simp only [value,spectral,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [sign_add (ip (b + f x)),← mul_assoc,← dual_ip,sum_mul]
  refine sum_congr rfl ?_
  intro u _
  rw [← sign_add,← sign_add,dot_add]
  congr 1
  ring


theorem spectral_nonneg (f : V →ₗ[Bit] Block t) (a : V →ₗ[Bit] Bit) (u : Block t) :
    0 ≤ spectral f a u := by
  apply hom_nonneg
  intro x y
  rw [map_add,dot_add,map_add]
  ring

open Module

theorem kernel_count (f : V →ₗ[Bit] Block t) :
    #({x : V | f x = 0} : Finset V) = 2 ^ finrank Bit (LinearMap.ker f) := by
  have q := Module.card_eq_pow_finrank (K := Bit) (V := LinearMap.ker f)
  have e : Fintype.card Bit = 2 := by simp [Bit]
  have h : Fintype.card (LinearMap.ker f) =
      #({x : V | f x = 0} : Finset V) := by
    rw [show Fintype.card (LinearMap.ker f) =
      Fintype.card {x : V // x ∈ LinearMap.ker f} from rfl,
      Fintype.card_subtype]
    simp [LinearMap.mem_ker]
  rw [e,h] at q
  exact q

theorem spectral_mass (f : V →ₗ[Bit] Block t) (a : V →ₗ[Bit] Bit) :
    ∑ u, spectral f a u ≤ (4:ℤ)^t * 2^finrank Bit (LinearMap.ker f) := by
  have h (x : V) : ∑ u, sign (dot u (f x) + a x) ≤
      (4:ℤ)^t * if f x = 0 then 1 else 0 := by
    simp only [sign_add,← sum_mul,raw_ortho]
    by_cases e : f x = 0
    · simp only [e,if_true,mul_one]
      have : sign (a x) ≤ 1 := by unfold sign; split <;> norm_num
      exact mul_le_of_le_one_right (by positivity) this
    simp [e]
  unfold spectral
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun x _ => h x))
  rw [← mul_sum,sum_boole,kernel_count,Nat.cast_pow]
  norm_num

theorem image_sign (f : V →ₗ[Bit] Block t) (a : V →ₗ[Bit] Bit) (b : Block t) (d : Bit) :
    |value f a b d| ≤ (2:ℤ)^t * 2^finrank Bit (LinearMap.ker f) := by
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2^t by positivity)
  have u : (2:ℤ)^t * |value f a b d| =
      |∑ v, sign (ip v + dot v b + d) * spectral f a v| := by
    rw [← dual_value,abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 2^t by positivity)]
  rw [u,← mul_assoc,← mul_pow,show (2:ℤ)*2 = 4 by norm_num]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (spectral_mass f a)
  apply sum_le_sum
  intro v _
  rw [abs_mul,abs_of_nonneg (spectral_nonneg f a v)]
  have p (x : Bit) : |sign x| = 1 := by unfold sign; split <;> norm_num
  rw [p,one_mul]

theorem phase_bound (f : V →ₗ[Bit] Block t) (a : V →ₗ[Bit] Bit)
    (b : Block t) (d : Bit) (k : ℕ) (h : t+k ≤ finrank Bit (LinearMap.range f)) :
    |value f a b d| * (2:ℤ)^k ≤ Fintype.card V := by
  apply le_trans (mul_le_mul_of_nonneg_right (image_sign f a b d) (by positivity))
  have p := f.finrank_range_add_finrank_ker
  rw [Module.card_eq_pow_finrank (K := Bit) (V := V),show Fintype.card Bit = 2 by simp [Bit],
    Nat.cast_pow,Nat.cast_ofNat,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Direct.Weak
