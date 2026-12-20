import Direct.FanBridge
import Direct.FanBounded

/-! An explicit conversion theorem for normalized signed read-once threshold formulas. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

/-- Normalized signed read-once threshold formulas. The side block
constructor uses only disjoint signed raw literals. The last condition
makes the supports of all child procedures pairwise disjoint.
The first index is the exact evaluation tree, the second its reduced syntax. -/
inductive Fits (high : Input I) : DT I → Rose → Prop where
  | gate {os ws : List (DT I)} {l : List (DT I × Rose)} {q : ℕ} {b : Bool} :
      legal (os.length+ws.length) ws.length q l.length →
      (∀ t ∈ os, pureBlock high true t) →
      (∀ t ∈ ws, pureBlock high false t) →
      (∀ p ∈ l, Fits high p.1 p.2) →
      splitUp ((os++ws)++recordTrees l) →
      Fits high (signal b (sweep (q+1) ((os++ws)++recordTrees l)))
        (.gate (os.length+ws.length) ws.length q b (l.map Prod.snd))

theorem semantics {high : Input I} {t : DT I} {z : Rose} (fits : Fits high t z) :
    sound high t z := by
  induction fits with
  | @gate os ws l q b legalAt ho ha _ part ih =>
    obtain ⟨a,d,u,v⟩ := batch ih
    have freshAll : ∀ t ∈ ((os++ws)++recordTrees l), fresh t := by
      intro t ht
      rcases List.mem_append.mp ht with sideTest|mix
      · rcases List.mem_append.mp sideTest with left|right
        · exact (block_ok (ho _ left)).1
        exact (block_ok (ha _ right)).1
      exact d _ mix
    have len : legal (os.length+ws.length) ws.length q (l.map Prod.snd).length :=
      by rwa [List.length_map]
    have e : (l.map Prod.snd).map table = recordRegs l := by
      simp [List.map_map,recordRegs,Function.comp_def]
    exact ⟨.gate len a,signal_fresh (sweep_fresh _ _ part freshAll) _,
      by rw [table,e];exact feed_gate ho ha u part q b,fun x => by
        rw [signal_count,table,e]
        exact gate_count high x os ws _ ho ha _ _ (v x)⟩

variable [Fintype I]

/-- Conversion for a supplied normalized read-once threshold formula.
All growth, realizability, cost and probability bounds are derived.
The comparator may repeat bits and need not respect the gate decomposition. -/
theorem conversion {high : Input I} {t u : DT I} {z : Rose}
    (fits : Fits high t z) (agree : ∀ x, t.run x = u.run x)
    {k : ℕ} (given : u.leaves ≤ 2^k) (m : ℕ) {e : ℚ} (acc : (1/2:ℚ)^m ≤ e) :
    let n := 3*(1+10*k+m)
    (trim n t).leaves ≤ 2^n ∧ loss (trim n t) u ≤ (Fintype.card (Input I) : ℚ) * e := by
  obtain ⟨properTree,fr,embed,cap⟩ := semantics fits
  have onBits : realizes (fun x => interp x t) u := by
    intro x
    dsimp only
    rw [interp_bool,agree]
  exact transfer (multi fr) onBits properTree embed given agree fr cap m acc

theorem pure_conversion {high : Input I} {t : DT I} {b : Bool}
    (side : pureBlock high b t) (k m : ℕ) {e : ℚ} (acc : (1/2:ℚ)^m ≤ e) :
    let n := 3*(1+10*k+m)
    (trim n t).leaves ≤ 2^n ∧ loss (trim n t) t ≤ (Fintype.card (Input I) : ℚ) * e := by
  obtain ⟨fr,charge⟩ := block_ok side
  exact truncate_guarantee (r := 1+10*k) (high := high) fr
    (fun x => by rw [charge,fee];split <;> omega) m acc

end Direct.Fan
