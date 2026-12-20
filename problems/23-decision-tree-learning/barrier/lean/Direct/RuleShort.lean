import Direct.RulePairs

/-! Three applications of the local construction. The last one gives
base a+2 with at most nine new coordinates, independent of the dimension. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

variable {I : Type} [DecidableEq I] [Fintype I] {h : ℕ} {v : ℝ} {f : Fn I}
  {D : Finset I} {a : ℕ}

theorem make_stage (vp : 2 ≤ v)
    (supports : ∀ d, 3 ≤ d → ∃ A C u, Rates d ((d:ℝ)+v) u A C ∧
      Side I d h ((d:ℝ)+v) u) :
    Stage I v (h+2) := by
  intro D f a data low nf
  obtain ⟨B,le,high⟩ := highest low nf
  have pos : 0 < (B.card:ℝ)+v := by linarith only [vp,Nat.cast_nonneg (α := ℝ) B.card]
  have cmp : (B.card:ℝ)+v ≤ (a:ℝ)+v :=
    add_le_add (by exact_mod_cast le) le_rfl
  refine Serve.change ?_ pos cmp
  by_cases big : 3 ≤ B.card
  · obtain ⟨A,C,u,rates,outside⟩ := supports B.card big
    obtain ⟨o,norm⟩ := origin high
    obtain ⟨b⟩ := choose_prices high big norm
    exact Budget.finish (b := b) (A := A) (C := C) (u := u) ⟨data,rates,outside⟩
  have lo : (B.card:ℝ) ≤ 2 := by exact_mod_cast (show B.card ≤ 2 by omega)
  have e := elementary high data ((B.card:ℝ)+v)
  apply (e.widen (Subset.refl _) le_rfl (by omega : 1 ≤ h+2)).relax _ fun _ _ t => t
  rw [div_le_one pos]
  linarith

theorem start : Stage I 4 3 := by
  refine make_stage (h := 1) (by norm_num) ?_
  intro d big
  exact ⟨_,_,_,rough big le_rfl,Side.base (by positivity)⟩

theorem improve (vp : 2 ≤ v) (hh : 1 ≤ h) (prior : Stage I (v+1) h) :
    Stage I v (h+3) := by
  refine make_stage (h := h+1) vp ?_
  intro d big
  exact ⟨_,_,_,fine big (by linarith),Side.next prior big hh (by linarith)⟩

theorem middle : Stage I 3 6 := by
  apply improve (h := 3) (by norm_num) (by decide)
  norm_num
  exact start

theorem short_rules (data : Uses D f) (low : Low a f) (nf : ¬Flat f) :
    Serve D 1 9 ((a:ℝ)+2) 1 (Mono f) := by
  have final : Stage I 2 9 := by
    apply improve (h := 6) (by norm_num) (by decide)
    norm_num
    exact middle
  exact final data low nf

end Direct.Primes.Flow
