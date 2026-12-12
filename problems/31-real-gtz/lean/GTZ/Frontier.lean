import GTZ.Grid

/-!
Split the traversal into an initial finite tree and independent calls
to the original visit function. No interval operation is modified.
-/
namespace GTZ.Grid

structure Job where
  box : Box
  fuel : Nat

def Job.run (j : Job) : Nat := visit j.box j.fuel

inductive Frontier where
  | closed
  | task (j : Job)
  | pair (l r : Frontier)

namespace Frontier

/-- An unresolved box is represented by a job with zero fuel. It cannot
silently disappear from the list of required checks. -/
def plan (d : Nat) (p : Box) (k : Nat) : Frontier :=
  match d, k with
  | 0, _ => .task ⟨p,k⟩
  | _+1, 0 => .task ⟨p,0⟩
  | n+1, t+1 =>
    match contract p 5 with
    | none => .closed
    | some v =>
      if terminal v then .closed else
        let i := widest v
        let x := v.get i
        if x.hi - x.lo < 2 then .task ⟨v,0⟩ else
          let m := middle x
          .pair (plan n (left v i m) t) (plan n (right v i m) t)

def jobs : Frontier → List Job
  | .closed => []
  | .task j => [j]
  | .pair l r => l.jobs ++ r.jobs

def initialNodes : Frontier → Nat
  | .closed => 1
  | .task _ => 0
  | .pair l r => 1 + l.initialNodes + r.initialNodes

def value : Frontier → Nat
  | .closed => 1
  | .task j => j.run
  | .pair l r =>
    let a := value l
    if a = 0 then 0 else
      let b := value r
      if b = 0 then 0 else 1+a+b

end Frontier
end GTZ.Grid
