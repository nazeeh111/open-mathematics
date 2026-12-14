import MachineAccumulator

/-! Closure under a bounded sum, including the case of no terms.
The bound on the whole sum bounds all intermediate partial sums. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Columns
variable {f g : State → Nat}

def total (f g : State → Nat) (s : State) := sums (fun i => g (s.push i)) (f s)

theorem total_expr (a : Expressed f) (b : Expressed g) : Expressed (total f g) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  exact ⟨.sum c d,fun s => by simp only [Code.val,total,hc,hd]⟩

theorem Realizes.sum (a : Realizes f) (d : Realizes g) : Realizes (total f g) := by
  have e := total_expr a.expr d.expr
  refine ⟨e,?_⟩
  intro X B ρ k L lim free useL
  let n := fun x => f ((ρ x).view L)
  let term := fun x i => g (((ρ x).view L).push i)
  let acc := fun x => sums (term x)
  let s := fun x i => progress (ρ x) k (n x) i (acc x i)
  have count : PBound B n := a.expr.bound lim L
  have sumBound : PBound B (fun x => acc x (n x)) := e.bound lim L
  have body : Works (fun a : LoopIndex n => B a.val.1)
      (fun a => s a.val.1 a.val.2) (fun a => s a.val.1 (a.val.2+1)) := by
    let x := fun a : LoopIndex n => a.val.1
    let i := fun a : LoopIndex n => a.val.2
    let v := fun a => acc (x a) (i a)
    have ne (a : LoopIndex n) : i a < n (x a) := a.property
    have ip : PBound (fun a => B (x a)) i :=
      (count.pull x).mono (fun a => Nat.le_of_lt (ne a))
    have ap : PBound (fun a => B (x a)) v :=
      (sumBound.pull x).mono (fun a => Columns.mono _ (Nat.le_of_lt (ne a)))
    have fr : Fresh (fun a => ρ (x a)) k := fun a => free (x a)
    have regs := (lim.pull x).progress k (count.pull x) ip ap
    have room := fr.progress (fun a => n (x a)) i v
    have h := d.compute regs room useL.bind
    have bound := d.expr.bound regs (bindLoc k L)
    simp only [view_progress _ useL] at h bound
    exact h.seq (Works.advance fr (lim.pull x) (count.pull x) ip ap bound)
  have loop := Works.repeat count (k+1) s
    (fun x i h => by simp [s,progress]; omega) (fun x => by simp [s,progress]) body
  have beginSum : Works B ρ (fun x => s x 0) := by
    have del : Fresh ρ (k+1) := fun x i hi => free x i (by omega)
    exact (a.compute lim del useL.next).congr
      (fun x => progress_begin (ρ x) (free x k (Nat.le_refl _)) (free x (k+2) (by omega)) (n x))
  have bound : PBound B (fun x => (s x (n x)).reg (k+2)) := by
    simpa only [s,progress,Bank.at_set] using count
  exact ((beginSum.seq loop).seq (Works.clear bound)).congr
    (fun x => progress_end (ρ x) (free x (k+1) (by omega)) (free x (k+2) (by omega))
      (n x) (acc x (n x)))

def pop (s : State) : State := ⟨s.tape,fun i => s.reg (i+1)⟩

theorem pop_push (s : State) (i : Nat) : pop (s.push i) = s := rfl

theorem Realizes.up (r : Realizes f) : Realizes (fun s => f (pop s)) := by
  constructor
  · obtain ⟨c,hc⟩ := r.expr
    refine ⟨c.raiseAt 0,fun s => ?_⟩
    have h : Renamed (pop s) s 0 := ⟨rfl,fun i => by simp [bump,pop]⟩
    rw [c.weaken h,hc]
  · intro X B ρ k L lim free useL
    have l : Uses (fun i => L (i+1)) k := fun i => useL (i+1)
    exact r.compute lim free l

end ThreeRows.Bounded.Tableau.TapeMachine
