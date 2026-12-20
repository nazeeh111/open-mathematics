import Direct.FlowCone
import Direct.RuleShort

/-! Turn the short rules into a weighted graph of canonical extensions.
The local choice depends only on the remaining coordinates, degree bound and function. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

variable {I : Type} [DecidableEq I] [Fintype I] {a t k : ℕ} {f g : Fn I}
  {p z : Pattern I} {P T D : Finset I} {x : Input I}

def H (a : ℕ) := (a:ℝ)+2

theorem base_one (a : ℕ) : 1 ≤ H a := by unfold H; linarith only [Nat.cast_nonneg (α := ℝ) a]

/-- Fixed once for each support and restricted function. -/
def strategy (a : ℕ) (D : Finset I) (g : Fn I) : Rule I :=
  if ok : Uses D g ∧ Low a g ∧ ¬Flat g then
    (short_rules ok.1 ok.2.1 ok.2.2).get.choose
  else Rule.none

theorem valid (data : Uses D g) (deg : Low a g) :
    (strategy a D g).safe D 1 9 ∧ (strategy a D g).eval (fee (H a)) ≤ 1 ∧
    (¬Flat g → ∀ P x, Mono g P x → 1 ≤ (strategy a D g).eval (reward P x)) := by
  unfold strategy
  split
  · rename_i h
    obtain ⟨s,c,r⟩ := (short_rules h.1 h.2.1 h.2.2).get.choose_spec
    exact ⟨s,c,fun _ => r⟩
  rename_i h
  exact ⟨Rule.none_safe,zero_le_one,fun nf => (h ⟨data,deg,nf⟩).elim⟩

def router (a : ℕ) (f : Fn I) (p : Pattern I) :=
  strategy a (univ \ p.1) (pin p.1 p.2 f)

theorem router_spec (deg : Low a f) (p : Pattern I) :
    (router a f p).safe (univ \ p.1) 1 9 ∧ (router a f p).eval (fee (H a)) ≤ 1 ∧
    (¬Flat (pin p.1 p.2 f) → ∀ P x, Mono (pin p.1 p.2 f) P x →
      1 ≤ (router a f p).eval (reward P x)) :=
  valid (data_pinned f p) (pin_low deg _ _)

def whereTo (p z : Pattern I) : Val I :=
  fun T y => if z = advance p T y then 1 else 0

def send (a : ℕ) (f : Fn I) (p z : Pattern I) := (router a f p).eval (whereTo p z)

theorem send_nn (deg : Low a f) (p z : Pattern I) : 0 ≤ send a f p z := by
  refine (router_spec deg p).1.nn ?_
  intro T y _
  unfold whereTo
  split <;> simp

theorem support (deg : Low a f) (w : send a f p z ≠ 0) :
    ¬Flat (pin p.1 p.2 f) ∧ width p < width z ∧ width z ≤ width p+9 ∧
    z.2 = trim z.1 z.2 ∧ agrees z.1 z.2 p.1 p.2 := by
  constructor
  · intro flat
    have no : ¬ (Uses (univ \ p.1) (pin p.1 p.2 f) ∧ Low a (pin p.1 p.2 f) ∧
        ¬Flat (pin p.1 p.2 f)) := fun h => h.2.2 flat
    apply w
    rw [send,router,strategy,dif_neg no]
    rfl
  by_contra no
  apply w
  apply le_antisymm _ (send_nn deg _ _)
  rw [send,← (router a f p).nil_val]
  refine (router_spec deg p).1 _ _ ?_
  intro T y t
  have ne : z ≠ advance p T y := by rintro rfl; exact no (fresh p t y)
  rw [whereTo,if_neg ne]

theorem send_sum (a : ℕ) (f : Fn I) (p : Pattern I) (v : Pattern I → ℝ) :
    (∑ z, send a f p z * v z) = (router a f p).eval (fun T y => v (advance p T y)) := by
  let R := router a f p
  let F := fun z T y => whereTo p z T y * v z
  calc
    _ = ∑ z, R.eval (F z) := sum_congr rfl fun z _ => (R.right (v z) (whereTo p z)).symm
    _ = R.eval (fun T y => ∑ z, F z T y) := (R.total univ F).symm
    _ = _ := by
      simp only [F,whereTo,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,R]

theorem send_cost (deg : Low a f) (p : Pattern I) :
    ∑ z, send a f p z * disc (H a) (width z) ≤ disc (H a) (width p) := by
  rw [send_sum a f p (fun z => disc (H a) (width z))]
  obtain ⟨r,c,_⟩ := router_spec deg p
  have pos : 0 ≤ H a := le_trans zero_le_one (base_one a)
  have t := mul_le_mul_of_nonneg_left c (pow_nonneg (one_div_nonneg.mpr pos) (width p))
  rw [mul_one,← Rule.mul] at t
  refine le_trans (r _ _ ?_) t
  intro T y ok
  rw [width_advance p ok y,disc,pow_add]
  exact le_rfl

def plan (deg : Low a f) : Plan (Pattern I) width (H a) where
  root := initial I
  start := card_empty
  base := base_one a
  w := send a f
  pos := send_nn deg
  nextRank := fun _ _ w => (support deg w).2.1
  bound := send_cost deg

end Direct.Primes.Flow
