import Direct.FitThreshold
import Direct.FitOpt
import Direct.FitPrune

/-! # The tree computed in one round -/

open UniformBarrier
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

variable {I J : Type} [Fintype J] [Fintype I]
    {p : Plan} {W : J → Input I} {f : Input I → Bool} {ν : ℚ}

section
variable [DecidableEq I]

theorem Accurate.total (acc : Accurate p W f ν)
    (o : DT I) (F : Face I) (fr : Fresh o F) :
    |Opt.score (fee W f) F o - error f F o| ≤ ν := by
  induction o generalizing F with
  | leaf b => exact acc.label F b
  | ask i l r il ir =>
    obtain ⟨a, hl, hr⟩ := fr
    obtain ⟨lo1,hi1⟩ := abs_le.mp (il _ hl)
    obtain ⟨lo2,hi2⟩ := abs_le.mp (ir _ hr)
    rw [Opt.score_ask, abs_le]
    have eq := error_ask f a l r
    constructor <;> linarith only [lo1,hi1,lo2,hi2,eq]

theorem Accurate.total_root (acc : Accurate p W f ν) (o : DT I) (fr : Fresh o blank) :
    |Opt.score (fee W f) blank o - dist f o.run| ≤ ν := by
  simpa only [error,rest_blank] using acc.total o blank fr

theorem support_positive (v : Valid p ν) (acc : Accurate p W f ν)
    (o : DT I) (F : Face I)
    (ok : Supported (fun G i => permit p W f G i = true) F o) :
    Supported (fun G i => 0 < influence f G i) F o := by
  induction o generalizing F with
  | leaf => exact True.intro
  | ask i l r il ir =>
    obtain ⟨use,hl,hr⟩ := ok
    have bound := ((permit_sandwich v acc F i).2 use).2
    have pos : 0 < weight f p.α F := add_pos_of_nonneg_of_pos (minority_nonneg _ _) v.floor
    exact ⟨lt_of_lt_of_le (mul_pos (div_pos v.keep (by norm_num)) pos) bound,il _ hl,ir _ hr⟩

end

theorem Valid.round_slack (v : Valid p ν) {x : ℚ} (hx : 0 ≤ x) :
    (p.s:ℚ) / 2^p.h + (p.h * p.τ / 2 + p.s * p.c)*(x+p.α) + 2*ν ≤ p.β*x+p.α := by
  have gain : p.h * p.τ / 2 + p.s * p.c ≤ p.β / 2 :=
    by linarith only [v.depth,v.stops]
  have first := mul_le_mul_of_nonneg_right gain hx
  have last := mul_le_mul_of_nonneg_right gain v.floor.le
  have err := v.tight.trans (mul_le_of_le_one_left v.floor.le v.unit)
  linarith only [first,last,err,v.tail,mul_nonneg v.decay.le hx,
    mul_le_mul_of_nonneg_right v.half v.floor.le, v.floor]

variable [LinearOrder I]

/-- The parameters, query centers and target values suffice for this call. -/
def fitOnce (p : Plan) (W : J → Input I) (f : Input I → Bool) : DT I :=
  Opt.solve (permit p W f) (fee W f) p.h p.s

theorem fit_once (v : Valid p ν) (t : DT I) (size : t.leaves ≤ p.s)
    (acc : Accurate p W t.run ν) :
    let o := fitOnce p W t.run
    Fresh o blank ∧ o.leaves ≤ p.s ∧ depth o ≤ p.h ∧
    Supported (fun G i => 0 < influence t.run G i) blank o ∧
    dist t.run o.run ≤ p.β * minority t.run blank + p.α := by
  let tests := permit p W t.run
  obtain ⟨u,fr,short,leaves,ok,cost⟩ :=
    prune_witness (h := p.h) (ok := fun G i => tests G i = true) t size v.floor.le
      v.keep.le v.use.le (fun F i _ => (permit_sandwich v acc F i).1)
  obtain ⟨fresh,dep,sml,pass,best⟩ := Opt.solve_spec tests (fee W t.run) p.h v.leaves
  refine ⟨fresh,sml,dep,support_positive v acc _ blank pass,?_⟩
  have low := (abs_le.mp (acc.total_root _ fresh)).1
  have high := (abs_le.mp (acc.total_root u fr)).2
  have comp := best u fr short leaves ok
  have slack := v.round_slack (minority_nonneg t.run blank)
  unfold weight at cost
  unfold fitOnce
  dsimp [tests] at low comp
  linarith only [low,high,comp,cost,slack]

end Direct.Fit
