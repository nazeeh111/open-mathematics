import Direct.DepthSplit

/-! Give the two possible values different nonnegative weights. One
weight may vanish, in which case only primes compatible with one point contribute. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth

set_option maxHeartbeats 1800000

variable {I J : Type} {w : Bool → ℝ} {A : Finset J} {P : J → Finset I} {x : J → Input I}
  {T : Finset I} {y z : Input I}

def cost (w : Bool → ℝ) (T : Finset I) (y : Input I) := ∏ i ∈ T, w (y i)
def mass (w : Bool → ℝ) (A : Finset J) (P : J → Finset I) (x : J → Input I) :=
  ∑ j ∈ A, cost w (P j) (x j)

theorem cost_nn (pos : ∀ b, 0 ≤ w b) (T : Finset I) (y : Input I) : 0 ≤ cost w T y :=
  by
    induction T using Finset.induction_on with
    | empty => simp [cost]
    | @insert i T out ih => rw [cost,prod_insert out];exact mul_nonneg (pos _) ih

theorem mass_nn (pos : ∀ b, 0 ≤ w b) (A : Finset J) (P : J → Finset I) (x : J → Input I) :
    0 ≤ mass w A P x := sum_nonneg fun _ _ => cost_nn pos _ _

theorem cost_same (w : Bool → ℝ) (a : Agrees T y z) : cost w T y = cost w T z := by
  apply prod_congr rfl
  exact fun i h => congrArg w (a i h)

theorem cost_record [DecidableEq I] (w : Bool → ℝ) (T : Finset I) (x : Input I) :
    cost w T (trim T x) = cost w T x := cost_same w (agree_trim _ _)

theorem mass_split (w : Bool → ℝ) (A : Finset J) (P : J → Finset I) (x : J → Input I)
    (test : J → Prop) :
    mass w A P x = mass w (portion A test) P x + mass w (portion A (fun j => ¬test j)) P x := by
  simp only [mass,portion,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases p : test j <;> simp [p]

theorem mass_factor [DecidableEq I] (w : Bool → ℝ) (s : Includes A P x T y) :
    mass w A P x = mass w A (fun j => P j \ T) x * cost w T y := by
  unfold mass
  rw [sum_mul]
  apply sum_congr rfl
  intro j h
  rw [← cost_same w (s j h).2,cost,cost,cost,prod_sdiff (s j h).1]

theorem fixed_mass (pos : ∀ b, 0 ≤ w b) (v : Distinct A P x)
    (s : Includes A P x T y) (exactly : ∀ j ∈ A, P j = T) :
    mass w A P x ≤ cost w T y := by
  have h : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj l hl
    apply v _ hj _ hl ((exactly _ hj).trans (exactly _ hl).symm)
    rw [exactly _ hj]
    exact fun i hi => ((s _ hj).2 _ hi).trans ((s _ hl).2 _ hi).symm
  have e : ∀ j ∈ A, cost w (P j) (x j) = cost w T y :=
    fun j hj => by rw [exactly j hj]; exact cost_same w (s j hj).2
  rw [mass,sum_congr rfl e,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (cost_nn pos _ _) (by exact_mod_cast h)

theorem mass_cover {K : Type} (pos : ∀ b, 0 ≤ w b) (E : Finset K)
    (g : K → J → Prop) (hit : ∀ j ∈ A, ∃ k ∈ E, g k j) :
    mass w A P x ≤ ∑ k ∈ E, mass w (portion A (g k)) P x := by
  simp only [mass,portion,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  obtain ⟨k,hk,yes⟩ := hit j hj
  have h := single_le_sum (s := E) (f := fun t => if g t j then cost w (P j) (x j) else 0)
    (fun a _ => by dsimp only; split; exact cost_nn pos _ _; exact le_rfl) hk
  simpa only [if_pos yes] using h

end Direct.Primes.Depth
