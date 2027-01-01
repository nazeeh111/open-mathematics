import Direct.FitLaw
import Direct.FitInfluence
import Direct.FitThreshold
import Direct.FitOpt

/-!
# Counting the table filled by one fit

A coordinate still free on a face has joint pivotal mass equal to
its conditional influence times the mass of the face. Summing the
latter expression over all coordinates avoids treating old pins
as available candidates.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fit
open Repetition Repetition.Cut Repetition.Prune

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    {W : J → Input I} {p : Plan} {ν : ℚ} {f : Input I → Bool}
    {k b q m D : ℕ}

def signal (f : Input I → Bool) (G : Face I) (i : I) : ℚ :=
  influence f G i / 2 ^ width G

theorem signal_free (f : Input I → Bool) {i : I} {G : Face I} (a : G i = none) :
    signal f G i = joint f G i := by
  rw [signal,influence_eq f a,mul_div_cancel_left₀ _ (by positivity)]

theorem Valid.tail_weight (v : Valid p ν) : (p.s : ℚ) ≤ p.α * 2^p.h :=
  (div_le_iff₀ (by positivity)).mp (v.tail.trans (by linarith only [v.floor]))

theorem signal_total (v : Valid p ν) (t : DT I) (size : t.leaves ≤ p.s) (G : Face I) :
    (∑ i, signal t.run G i) ≤ 2 * (p.h : ℚ) * mass t.run p.α G := by
  simp only [signal,mass,div_eq_mul_inv,← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (total_influence_weight t G v.floor.le v.height size v.tail_weight) (by positivity)

theorem fit_moves (v : Valid p ν) (acc : Accurate p W f ν)
    (room : 4 ≤ p.c * 2^k) :
    Moves (mass f p.α) (signal f) k (p.τ/4) (Opt.Allowed (permit p W f)) where
  positive := mass_pos f v.floor
  fresh := fun _ _ step => step.1
  popular := by
    intro G i step
    have bound := ((permit_sandwich v acc G i).2 step.2).1
    rw [mass_blank]
    have le := mul_le_mul_of_nonneg_right room (weight_pos f v.floor blank).le
    have up := mul_le_mul_of_nonneg_right bound (pow_nonneg (zero_le_two : (0:ℚ) ≤ 2) k)
    linarith only [le,up]
  strong := by
    intro G i step
    rw [mass,signal,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((permit_sandwich v acc G i).2 step.2).2 (by positivity)
  drop := fun _ _ step a => mass_pin_le f v.floor.le step.1 a
  mono := by
    intro G H sub i free
    rw [signal_free f free,signal_free f (sub.free free)]
    exact joint_mono f sub _

/-- These are integer bounds on phase numbers, coordinate lists,
and the density of the probability law. -/
structure Dimensions (p : Plan) (D k b q m : ℕ) : Prop where
  active : 4 ≤ p.c * 2^k
  density : 1 + p.α ≤ p.α * 2^(3*D)
  positive : 1 ≤ k
  size : k ≤ D
  cover : k ≤ b*q
  phases : 0 < q
  names : 2 * (p.h : ℚ) * 2^b ≤ m * (p.τ/4)

theorem fit_dictionary (v : Valid p ν) (t : DT I) (size : t.leaves ≤ p.s)
    (acc : Accurate p W t.run ν) (dm : Dimensions p D k b q m) :
    (Ledger.dictionary (Opt.Allowed (permit p W t.run))).card ≤
      phaseCap (Fintype.card I) D k q m := by
  obtain ⟨w, law⟩ := witness_law t.run v.floor dm.density
  exact count_dictionary (fit_moves v acc dm.active) (div_pos v.keep (by norm_num))
    dm.positive dm.size dm.cover dm.phases dm.names
    (fun G i => div_nonneg (influence_nonneg _ _ _) (by positivity))
    (signal_total v t size) law

section
variable {R : Type} [LinearOrder R] [Fintype R] {w : J → Input R}

/-- Count the actual entries, with a separate copy for each leaf budget. -/
theorem fit_cells (v : Valid p ν) (t : DT R) (size : t.leaves ≤ p.s)
    (acc : Accurate p w t.run ν) (dm : Dimensions p D k b q m) :
    let tests := permit p w t.run
    (∑ n ∈ range (p.h+1), (Opt.table tests (fee w t.run) p.s (p.h-n)
      (Opt.frontier tests n)).length) ≤ phaseCap (Fintype.card R) D k q m * p.s := by
  dsimp only
  rw [Opt.cell_count]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (fit_dictionary v t size acc dm))

end
end Direct.Fit
