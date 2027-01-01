import Direct.FitPruneBase
import Direct.FitDisc

/-!
# The executable admission test

The admission rule sees only data from a list of sample centers and
their neighbors. Halving each threshold keeps every required comparison
and still guarantees a quarter of its true threshold.
-/

open Finset UniformBarrier
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

structure Plan where
  s : ℕ
  h : ℕ
  α : ℚ
  β : ℚ
  c : ℚ
  τ : ℚ

/-- Numerical requirements for the stated parameters. -/
structure Valid (p : Plan) (ν : ℚ) : Prop where
  leaves : 1 ≤ p.s
  height : 1 ≤ p.h
  floor : 0 < p.α
  decay : 0 < p.β
  half : p.β ≤ 1/2
  keep : 0 < p.τ
  small : p.τ ≤ 1
  use : 0 < p.c
  unit : p.c ≤ 1
  tail : (p.s : ℚ) / 2^p.h ≤ p.α / 4
  depth : p.h * p.τ ≤ p.β / 2
  stops : p.s * p.c ≤ p.β / 4
  tight : 64*ν ≤ p.c * p.α
  localize : 64*ν ≤ p.τ * p.α

variable {I J : Type} [Fintype J]

def estimated (p : Plan) (W : J → Input I) (f : Input I → Bool) (F : Face I) : ℚ :=
  min (fee W f F false) (fee W f F true) + p.α

variable [Fintype I] [DecidableEq I]

def span (F : Face I) : ℕ := (univ.filter fun i => F i ≠ none).card

omit [DecidableEq I] in
theorem span_eq (F : Face I) : span F = width F := rfl

def permit (p : Plan) (W : J → Input I) (f : Input I → Bool) (F : Face I) (i : I) : Bool :=
  decide (span F < p.h ∧ p.c / 2 * estimated p W f blank ≤ estimated p W f F / 2^span F ∧
    p.τ / 2 * estimated p W f F ≤ edge W f F i)

variable {W : J → Input I} {f : Input I → Bool} {p : Plan} {ν δ : ℚ}

/-- Both kinds of local observation are compared with the actual
target on each overwritten cube. -/
structure Accurate (p : Plan) (W : J → Input I) (f : Input I → Bool) (ν : ℚ) : Prop where
  label : ∀ F b, |fee W f F b - error f F (.leaf b)| ≤ ν
  pivot : ∀ F i, |edge W f F i - influence f F i| ≤ ν

theorem Valid.accurate (v : Valid p ν) (reg : Regular W δ)
    (prec : (p.s : ℚ)^2 * δ ≤ ν) (t : DT I) (size : t.leaves ≤ p.s) :
    Accurate p W t.run ν := by
  have one : (1 : ℚ) ≤ p.s := by exact_mod_cast v.leaves
  have small : (p.s : ℚ) ≤ (p.s : ℚ)^2 := by
    rw [sq]
    exact le_mul_of_one_le_left (by positivity) one
  exact ⟨fun F b => (reg.fee_le t size F b).trans
    ((mul_le_mul_of_nonneg_right small reg.nonneg).trans prec),
    fun F i => (reg.edge_le t size F i).trans prec⟩

theorem Accurate.weight_bound (acc : Accurate p W f ν) (F : Face I) :
    |estimated p W f F - weight f p.α F| ≤ ν := by
  have low := abs_le.mp (acc.label F false)
  have high := abs_le.mp (acc.label F true)
  have down : minority f F - ν ≤ min (fee W f F false) (fee W f F true) := by
    apply le_min
    · linarith only [low.1,minority_le f F false]
    · linarith only [high.1,minority_le f F true]
  have up : min (fee W f F false) (fee W f F true) - ν ≤ minority f F := by
    apply le_min
    · linarith only [low.2,min_le_left (fee W f F false) (fee W f F true)]
    · linarith only [high.2,min_le_right (fee W f F false) (fee W f F true)]
  unfold estimated Direct.Fit.weight
  rw [abs_le]
  constructor <;> linarith only [up,down]

theorem Accurate.mass_bound (acc : Accurate p W f ν) (F : Face I) :
    |estimated p W f F / 2^width F - mass f p.α F| ≤ ν := by
  rw [mass, ← sub_div, abs_div, abs_of_pos (pow_pos (by norm_num : (0:ℚ) < 2) _)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (acc.weight_bound F)

theorem threshold_slack {x y u v z a e : ℚ}
    (hx : |u - x| ≤ e) (hy : |v - y| ≤ e)
    (h : 0 < z) (hz : z ≤ 1) (ha : a ≤ x) (tight : 64*e ≤ z*a) :
    (z*x ≤ y → z/2*u ≤ v) ∧ (z/2*u ≤ v → z/4*x ≤ y) := by
  have he := (abs_nonneg _).trans hy
  obtain ⟨low,up⟩ := abs_le.mp hx
  obtain ⟨lo,hi⟩ := abs_le.mp hy
  have small := tight.trans (mul_le_mul_of_nonneg_left ha h.le)
  have scale := mul_le_of_le_one_left he hz
  constructor
  · intro known
    linarith only [known,lo,small,scale,mul_le_mul_of_nonneg_left up h.le,he]
  intro known
  linarith only [known,hi,small,scale,mul_le_mul_of_nonneg_left low h.le,he]

theorem permit_sandwich (v : Valid p ν) (acc : Accurate p W f ν) (F : Face I) (i : I) :
    (width F < p.h → p.c * weight f p.α blank ≤ mass f p.α F →
      p.τ * weight f p.α F ≤ influence f F i → permit p W f F i = true) ∧
    (permit p W f F i = true →
      p.c / 4 * weight f p.α blank ≤ mass f p.α F ∧
      p.τ / 4 * weight f p.α F ≤ influence f F i) := by
  have floor (G : Face I) : p.α ≤ weight f p.α G :=
    le_add_of_nonneg_left (minority_nonneg f G)
  have first := threshold_slack (acc.weight_bound blank) (acc.mass_bound F)
    v.use v.unit (floor _) v.tight
  have second := threshold_slack (acc.weight_bound F) (acc.pivot F i)
    v.keep v.small (floor _) v.localize
  simp only [permit, span_eq, decide_eq_true_eq]
  exact ⟨fun x y z => ⟨x, first.1 y, second.1 z⟩,
    fun a => ⟨first.2 a.2.1, second.2 a.2.2⟩⟩

end Direct.Fit
