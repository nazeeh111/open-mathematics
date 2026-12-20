import Direct.FirstMajor

/-! Finite rational product expectations, including positive association for arbitrary common bias. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

namespace Product

variable {V : Type} {p : ℚ} {S : Finset V}

def wt (p : ℚ) (S T : Finset V) : ℚ :=
  p^T.card * (1-p)^(S.card-T.card)

def avg (p : ℚ) (S : Finset V) (f : Finset V → ℚ) : ℚ :=
  ∑ T ∈ S.powerset, wt p S T * f T

@[simp] theorem empty (p : ℚ) (f : Finset V → ℚ) : avg p ∅ f = f ∅ := by
  simp [avg,wt]

theorem split_bit [DecidableEq V] (p : ℚ) {i : V} (hi : i ∉ S) (f : Finset V → ℚ) :
    avg p (insert i S) f =
      (1-p)*avg p S f + p*avg p S (fun T => f (insert i T)) := by
  unfold avg
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl (fun T hT => ?_)
    have le := card_le_card (mem_powerset.mp hT)
    rw [wt,wt,card_insert_of_not_mem hi,
      show S.card+1-T.card = S.card-T.card+1 by omega,pow_succ]
    ring
  · refine sum_congr rfl (fun T hT => ?_)
    have miss : i ∉ T := fun e => hi (mem_powerset.mp hT e)
    rw [wt,wt,card_insert_of_not_mem hi,card_insert_of_not_mem miss,
      Nat.add_sub_add_right,pow_succ]
    ring

@[simp] theorem fixed (p a : ℚ) (S : Finset V) : avg p S (fun _ => a) = a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih => rw [split_bit p h,ih];ring

theorem mono (lo : 0 ≤ p) (hi : p ≤ 1) (S : Finset V)
    {f g : Finset V → ℚ} (e : ∀ T, f T ≤ g T) : avg p S f ≤ avg p S g := by
  apply sum_le_sum
  intro T _
  exact mul_le_mul_of_nonneg_left (e T)
    (mul_nonneg (pow_nonneg lo _) (pow_nonneg (sub_nonneg.mpr hi) _))

theorem nonneg (lo : 0 ≤ p) (hi : p ≤ 1) (S : Finset V)
    {f : Finset V → ℚ} (nf : ∀ T, 0 ≤ f T) : 0 ≤ avg p S f := by
  have h := mono lo hi S (f := fun _ => 0) nf
  rwa [fixed] at h

theorem add (p : ℚ) (S : Finset V) (f g : Finset V → ℚ) :
    avg p S (fun T => f T + g T) = avg p S f + avg p S g := by
  simp [avg,mul_add,sum_add_distrib]

theorem sum_avg {ι : Type} (p : ℚ) (S : Finset V) (J : Finset ι)
    (f : ι → Finset V → ℚ) :
    ∑ i ∈ J, avg p S (f i) = avg p S (fun t => ∑ i ∈ J, f i t) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

/-- Two decreasing functions of a binary product sample are
nonnegatively correlated. -/
theorem harris (lo : 0 ≤ p) (hi : p ≤ 1) (S : Finset V)
    (f g : Finset V → ℚ) (df : Antitone f) (dg : Antitone g) :
    avg p S f * avg p S g ≤ avg p S (fun T => f T * g T) := by
  induction S using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert i S fresh ih =>
    let f' := fun T : Finset V => f (insert i T)
    let g' := fun T : Finset V => g (insert i T)
    have ins : Monotone (fun T : Finset V => insert i T) :=
      fun _ _ h => insert_subset_insert i h
    have a := ih f g df dg
    have b := ih f' g' (df.comp_monotone ins) (dg.comp_monotone ins)
    have l : avg p S f' ≤ avg p S f := mono lo hi S (fun T => df (subset_insert i T))
    have r : avg p S g' ≤ avg p S g := mono lo hi S (fun T => dg (subset_insert i T))
    rw [split_bit p fresh,split_bit p fresh,split_bit p fresh]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left b lo))
    have c := mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi))
      (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r))
    dsimp [f',g'] at *
    linarith only [c]
end Product

end Direct.First
