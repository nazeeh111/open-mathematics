import Direct.FitOne
import Direct.FitMulti
import Direct.FitSearchBound
import Direct.FitDiscBias

/-!
# Learning with several rounds and a single family of query centers

The comparison tree enters the proof, never the program. The program
asks for labels on restrictions of the same query centers and their
neighbors. It writes a separate subtree on every old leaf.
-/

open Finset UniformBarrier
namespace Direct.Fit
open Repetition.Cut Repetition.Prune

variable {I J : Type} [LinearOrder I] [Fintype I] [Fintype J]
  {p : Plan} {W : J → Input I} {ν δ ε : ℚ} {k b q m D : ℕ}

def learn (p : Plan) (W : J → Input I) (r : ℕ) (f : Input I → Bool) : DT I :=
  refineTree (fitOnce p W) f r

/-- The local program retains no questions already fixed by an earlier
round, since its admitted questions all have positive influence. -/
theorem fit_spec (v : Valid p ν) (reg : Regular W δ) (prec : (p.s:ℚ)^2 * δ ≤ ν)
    (t : DT I) (size : t.leaves ≤ p.s) :
    (fitOnce p W t.run).leaves ≤ p.s ∧ depth (fitOnce p W t.run) ≤ p.h ∧
    Supported (fun G i => 0 < influence t.run G i) blank (fitOnce p W t.run) ∧
    dist t.run (fitOnce p W t.run).run ≤ p.β * minority t.run blank + p.α :=
  (fit_once v t size (v.accurate reg prec t size)).2

theorem fit_rounds (v : Valid p ν) (reg : Regular W δ) (prec : (p.s:ℚ)^2 * δ ≤ ν)
    (t : DT I) (size : t.leaves ≤ p.s) (r : ℕ) :
    let o := learn p W r t.run
    Fresh o blank ∧ depth o ≤ r*p.h ∧ o.leaves ≤ p.s^r ∧
    dist t.run o.run ≤ p.β^r + 2*p.α :=
  refineTree_of_supported t size r v.decay.le v.half v.floor.le (fit_spec v reg prec)

/-- Number of entries filled by the finite program on its local input,
including tables below branches discarded by the optimizer. -/
def entries (p : Plan) (W : J → Input I) (f : Input I → Bool) : ℕ :=
  let tests := permit p W f
  ∑ n ∈ range (p.h+1), (Opt.table tests (fee W f) p.s (p.h-n)
    (Opt.frontier tests n)).length

/-- The same estimate holds for all restrictions, whatever the earlier
choices of the optimizer. -/
theorem entries_bound (v : Valid p ν) (reg : Regular W δ) (prec : (p.s:ℚ)^2 * δ ≤ ν)
    (dm : Dimensions p D k b q m) (t : DT I) (size : t.leaves ≤ p.s) (F : Face I) :
    entries p W (rest t.run F) ≤ phaseCap (Fintype.card I) D k q m * p.s := by
  rw [← run_prune]
  have cap := (leaves_prune t F).trans size
  exact fit_cells v _ cap (v.accurate reg prec _ cap) dm

/-- A finite guarantee for the actual program. The last two terms
bound the number of invocations and the entries in any one table. -/
theorem learned (v : Valid p ν) (reg : Regular W δ) (prec : (p.s:ℚ)^2 * δ ≤ ν)
    (dm : Dimensions p D k b q m) (r : ℕ) (goal : p.β^r + 2*p.α ≤ ε)
    (t : DT I) (size : t.leaves ≤ p.s) :
    let o := learn p W r t.run
    Fresh o blank ∧ depth o ≤ r*p.h ∧ o.leaves ≤ p.s^r ∧
    ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) ≤ ε ∧
    (∑ j ∈ range r, (learn p W j t.run).leaves) ≤ r * p.s^r ∧
    ∀ F, entries p W (rest t.run F) ≤ phaseCap (Fintype.card I) D k q m * p.s := by
  have all := fit_rounds v reg prec t size
  obtain ⟨fr,dep,leaves,loss⟩ := all r
  rw [dist_card] at loss
  exact ⟨fr,dep,leaves,loss.trans goal,
    refineTree_calls_le (fit := fitOnce p W) (f := t.run) r v.leaves
      (fun j => (all j).2.2.1), entries_bound v reg prec dm t size⟩

end Direct.Fit
