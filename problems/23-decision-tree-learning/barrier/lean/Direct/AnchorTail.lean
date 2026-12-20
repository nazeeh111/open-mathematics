import Direct.AnchorViews
import Direct.AnchorMass

/-! The exact path law and an exponential bound valid at all depths. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

/-- A finite bound with no asymptotics and no restriction on path length. -/
theorem exponential (l d : ℕ) :
    tally l d * 3^d ≤ 4^l * 2^d := by
  have total : ∑ j ∈ range (l+1), (3:ℕ)^j * l.choose j = 4^l := by
    simpa using (add_pow (3:ℕ) 1 l).symm
  rw [tally,← total,sum_mul,sum_mul]
  apply sum_le_sum
  intro j _
  by_cases h : d ≤ j
  · rw [if_pos h]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,pow_add]
    have hi : (2:ℕ)^i ≤ 3^i := Nat.pow_le_pow_left (by decide) _
    calc
      _ = (3:ℕ)^d * (l.choose (d+i) * 2^d) * 2^i := by ring
      _ ≤ (3:ℕ)^d * (l.choose (d+i) * 2^d) * 3^i :=
        Nat.mul_le_mul_left _ hi
      _ = _ := by ring
  rw [if_neg h]
  simp

variable {I : Type} [DecidableEq I] [Fintype I]

theorem cone_bound (S : Finset I) (a b : Input I) (d : ℕ) :
    (cone S a b d).card * 3^d ≤ (trials I)^2 * 2^d := by
  apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ)<4^S.card by positivity)
  have e := cone_size S a b d
  calc
    _ = ((cone S a b d).card * 4^S.card) * 3^d := by ring
    _ = (trials I)^2 * (tally S.card d * 3^d) := by rw [e,mul_assoc]
    _ ≤ (trials I)^2 * (4^S.card * 2^d) := Nat.mul_le_mul_left _ (exponential _ _)
    _ = _ := by ring

def pairSet (P : sample I → Prop) := univ.filter P

def ratMass (P : sample I → Prop) : ℚ := (pairSet P).card / (trials I : ℚ)^2

def tailAt (l d : ℕ) : ℚ := (tally l d : ℚ) / 4^l

theorem mass_hit (S : Finset I) (a b : Input I) (d : ℕ) :
    ratMass (hits S a b d) = tailAt S.card d := by
  have pos : 0 < trials I := Fintype.card_pos
  unfold ratMass pairSet tailAt
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_comm (tally _ _ : ℚ)]
  exact_mod_cast cone_size S a b d

theorem tail_bound (l d : ℕ) : tailAt l d ≤ (2/3 : ℚ)^d := by
  unfold tailAt
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((2:ℚ)^d)]
  exact_mod_cast exponential l d

theorem pair_union {J : Type} (T : Finset J) (P : sample I → Prop)
    (E : J → sample I → Prop) (h : ∀ w, P w → ∃ j ∈ T, E j w) :
    ratMass P ≤ ∑ j ∈ T, ratMass (E j) := by
  have sub : pairSet P ⊆ T.biUnion fun j => pairSet (E j) := by
    intro w hw
    obtain ⟨j,hj,ho⟩ := h w (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,ho⟩⟩
  simp only [ratMass,div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    ((card_le_card sub).trans card_biUnion_le)) (inv_nonneg.mpr (sq_nonneg _))

def ones (I : Type) : Input I := fun _ => true

theorem path_union (t : UniformBarrier.Tree I) (P : sample I → Prop) (d : ℕ)
    (a b : Pattern I → Input I)
    (h : ∀ w, P w → ∃ p ∈ paths t, hits p.1 (a p) (b p) d w) :
    ratMass P ≤ ∑ p ∈ paths t, tailAt p.1.card d := by
  have bnd := pair_union (paths t) P (fun p => hits p.1 (a p) (b p) d) h
  simpa only [mass_hit] using bnd

theorem paths_exp (t : UniformBarrier.Tree I) (d : ℕ) :
    ∑ p ∈ paths t, tailAt p.1.card d ≤ (t.leaves : ℚ)*(2/3 : ℚ)^d := by
  calc
    _ ≤ ∑ _p ∈ paths t, (2/3 : ℚ)^d := sum_le_sum fun _ _ => tail_bound _ _
    _ = ((paths t).card : ℚ) * (2/3 : ℚ)^d := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast path_bound t) (by positivity)

end Direct.Anchor
