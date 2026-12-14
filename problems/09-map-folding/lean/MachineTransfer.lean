import MachineControl

/-! Transfer the contents of one register to another with either
sign, exhausting the source and leaving other registers unchanged. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine

variable {X : Type} {B : X → Nat} {f : X → Bank} {k j : Nat}

def adjust (plus : Bool) (a b : Nat) := if plus then a+b else a-b

theorem Works.adjust (plus : Bool) (ne : k ≠ j)
    (left : PBound B (fun x => (f x).reg k))
    (right : PBound B (fun x => (f x).reg j)) :
    Works B f (fun x =>
      ((f x).set k (TapeMachine.adjust plus ((f x).reg k) ((f x).reg j))).set j 0) := by
  let u := fun x => (f x).reg j
  let s := fun x i => ((f x).set k
    (TapeMachine.adjust plus ((f x).reg k) i)).set j (u x - i)
  have step : Works (fun a : LoopIndex u => B a.val.1)
      (fun a => s a.val.1 a.val.2) (fun a => s a.val.1 (a.val.2+1)) := by
    let x := fun a : LoopIndex u => a.val.1
    let i := fun a : LoopIndex u => a.val.2
    let v := fun a => s (x a) (i a)
    let r := fun a => s (x a) (i a+1)
    have target : PBound (fun a => B (x a)) (fun a => (v a).reg k) := by
      apply ((left.add right).pull x).mono
      intro a
      have h : i a < (f (x a)).reg j := a.property
      simp only [v,s,Bank.off_set ne,Bank.at_set,TapeMachine.adjust]
      split <;> omega
    have source : PBound (fun a => B (x a)) (fun a => (v a).reg j) := by
      apply (right.pull x).mono
      intro a
      simp [v,s,u]
    apply (Works.dec source).seq
    let w := fun a => (v a).set j ((v a).reg j-1)
    have wBound : PBound (fun a => B (x a)) (fun a => (w a).reg k) := by
      simpa only [w,Bank.off_set ne] using target
    have swap (a : LoopIndex u) (d : Nat) :
        (w a).set k d = ((f (x a)).set k d).set j (u (x a)-(i a+1)) := by
      dsimp only [w,v,s]
      rw [Bank.at_set,Bank.set_twice,Bank.commute _ _ _ (Ne.symm ne),Bank.set_twice,
        Nat.sub_sub]
    cases plus with
    | true =>
      apply (Works.inc wBound).congr
      intro a
      rw [swap]
      simp [w,v,s,Bank.off_set ne,TapeMachine.adjust,Nat.add_assoc,x,i]
    | false =>
      apply (Works.dec wBound).congr
      intro a
      rw [swap]
      simp [w,v,s,Bank.off_set ne,TapeMachine.adjust,Nat.sub_sub,x,i]
  have run := Works.repeat (u := u) right j s
    (fun x i hi => by simp [s]; omega) (fun x => by simp [s]) step
  have base : (fun x => s x 0) = f := by
    funext x
    cases plus <;> simp [s,u,TapeMachine.adjust]
  rw [base] at run
  exact run.congr (fun x => by simp [s,u])

end ThreeRows.Bounded.Tableau.TapeMachine
