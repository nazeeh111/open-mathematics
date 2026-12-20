import Direct.FanTally
import Direct.FanRose

/-! Substitution into the local disjoint threshold gates. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Fan
set_option maxHeartbeats 265000

variable {I : Type}

def signal (b : Bool) (t : DT I) := branch (.leaf b) (.leaf (!b)) t

theorem signal_count (b : Bool) (t : DT I) (high x : Input I) :
    count high x (signal b t) = count high x t := by
  simp [signal,cost_branch,count]

theorem signal_interp (b : Bool) (t : DT I) (x : Point I) :
    interp x (signal b t) = reflectOut b (interp x t) := by
  cases b <;> simp [signal,interp_branch,interp,digit,reflectOut]

theorem signal_fresh [DecidableEq I] {t : DT I} (h : fresh t) (b : Bool) :
    fresh (signal b t) :=
  fresh_branch h (by trivial) (by trivial) (by simp [area]) (by simp [area])

theorem feed_gate [DecidableEq I] {high : Input I} {os ws ts : List (DT I)}
    {regs : List Reg}
    (ok : ∀ t ∈ os, pureBlock high true t)
    (wa : ∀ t ∈ ws, pureBlock high false t)
    (children : ∀ xs, feeds regs xs → List.Forall₂ hits ts xs)
    (split : splitUp ((os++ws)++ts)) (q : ℕ) (b : Bool) :
    ∀ a ∈ (combine (os.length+ws.length) ws.length q b regs).out,
      hits (signal b (sweep (q+1) ((os++ws)++ts))) a := by
  rintro _ ⟨xs,hx,ys,hy,rfl⟩
  have h := append_hits (on_board ok wa hy) (children xs hx)
  obtain ⟨x,safeX,v⟩ := sweep_image (q+1) split h
  refine ⟨x,safeX,?_⟩
  rw [signal_interp,v,pass_perm (List.perm_append_comm)]

abbrev recordTrees (l : List (DT I × Rose)) := l.map Prod.fst
def recordRegs (l : List (DT I × Rose)) := l.map (fun p => table p.2)

def sound (high : Input I) (t : DT I) (z : Rose) : Prop :=
  proper z ∧ fresh t ∧ (∀ a ∈ (table z).out, hits t a) ∧
    ∀ x, count high x t ≤ (table z).budget

theorem batch {high : Input I} {l : List (DT I × Rose)}
    (h : ∀ p ∈ l, sound high p.1 p.2) :
    (∀ z ∈ l.map Prod.snd, proper z) ∧ (∀ t ∈ recordTrees l, fresh t) ∧
    (∀ xs, feeds (recordRegs l) xs → List.Forall₂ hits (recordTrees l) xs) ∧
    (∀ x, allCount high x (recordTrees l) ≤ budgetAt (recordRegs l)) := by
  induction l with
  | nil =>
    refine ⟨by simp,by simp [recordTrees],?_,by simp [allCount,recordTrees,budgetAt,recordRegs]⟩
    intro xs h
    cases h
    exact .nil
  | cons p l ih =>
    obtain ⟨pp,pf,ph,pc⟩ := h p List.mem_cons_self
    obtain ⟨sp,sf,sh,sc⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [List.map_cons,List.forall_mem_cons] using And.intro pp sp
    · simpa only [recordTrees,List.map_cons,List.forall_mem_cons] using And.intro pf sf
    · intro xs hx
      cases hx with
      | cons e rest => exact .cons (ph _ e) (sh _ rest)
    intro x
    have cap := Nat.add_le_add (pc x) (sc x)
    simpa only [budgetAt,allCount,recordTrees,recordRegs,List.map_cons,List.sum_cons] using cap

end Direct.Fan
