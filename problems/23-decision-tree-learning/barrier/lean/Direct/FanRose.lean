import Direct.FanLedger
import Direct.FanTree

/-! The size bound over the reduced syntax of all mixed gates. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

/-- The reduced mixed part of a formula. The number of pure sides is s,
of which the last a are nontrivial conjunctions. The local threshold
is q+1. The flag indicates an output complement at this edge. -/
inductive Rose where
  | gate (s a q : ℕ) (b : Bool) (children : List Rose)

def table : Rose → Reg
  | .gate s a q b ts => combine s a q b (ts.map table)

inductive proper : Rose → Prop where
  | gate {s a q : ℕ} {b : Bool} {ts : List Rose} :
      legal s a q ts.length → (∀ t ∈ ts, proper t) →
      proper (.gate s a q b ts)

theorem rose_sound {t : Rose} (ok : proper t) : (table t).good := by
  induction ok with
  | @gate s a q b ts law _ ih =>
    rw [table]
    apply book
    · rwa [List.length_map]
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact ih x hx

/-- The conclusion depends on the ordinary comparator only via its
leaf count. Reachability of the reduced probes is the semantic interface. -/
theorem tree_total {I : Type} [DecidableEq I] [Fintype I] (u : UniformBarrier.Tree I)
    {P : Point I → ℂ} (h : flat P) (rep : realizes P u)
    {t : Rose} (ok : proper t)
    (embed : ∀ a ∈ (table t).out, ∃ x, (∀ i, safe (x i)) ∧ P x = a) :
    (2:ℝ)^(table t).total ≤ (u.leaves : ℝ)^2 := by
  obtain ⟨_,_,p,l,r,pay⟩ := rose_sound ok
  obtain ⟨x,sx,vx⟩ := embed _ l
  obtain ⟨y,sy,vy⟩ := embed _ r
  rw [← vx,← vy] at pay
  exact pay.trans (pow_le_pow_left₀ (by positivity)
    (by linarith [diameter u P h rep sx sy]) 2)

theorem tree_budget {I : Type} [DecidableEq I] [Fintype I] (u : UniformBarrier.Tree I)
    {P : Point I → ℂ} (h : flat P) (rep : realizes P u)
    {t : Rose} (ok : proper t)
    (embed : ∀ a ∈ (table t).out, ∃ x, (∀ i, safe (x i)) ∧ P x = a)
    {m : ℕ} (given : u.leaves ≤ 2^m) :
    (table t).budget ≤ 10*m := by
  have e := tree_total u h rep ok embed
  have g : (u.leaves : ℝ) ≤ 2^m := by exact_mod_cast given
  have z := e.trans (pow_le_pow_left₀ (by positivity) g 2)
  rw [← pow_mul,pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)] at z
  have pay := (rose_sound ok).2.1
  omega

end Direct.Fan
