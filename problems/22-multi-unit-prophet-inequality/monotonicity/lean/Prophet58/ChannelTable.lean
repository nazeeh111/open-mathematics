import Prophet58.ChannelInput

/-! At a time step straddling the point where the upper profile
first decreases, the right endpoint uses a full unit jump. -/
namespace Prophet58.Channel

structure Table where
  meta : Meta
  first : Stage
  steps : List Step

def Table.bridge (d : Instance) (u : Stage) : List Step → Bool
  | [] => false
  | v::xs =>
    decide (800*(1+2*d.cap) ≤ u.tick ∨ v.dest.jump = S) &&
    match xs with
    | [] => true
    | w::ys => bridge d v.dest (w::ys)

def Table.finish (d : Instance) (h l : ℕ) : List Step → Bool
  | [] => false
  | [v] => Step.done d v h l
  | _::w::xs => finish d h l (w::xs)

def Table.valid (b : Table) : Bool :=
  let d := b.meta.task
  b.meta.ok && Step.initial d b.first &&
    bridge d b.first b.steps &&
    finish d b.meta.height b.meta.slope b.steps &&
    Step.chain d b.first b.steps

end Prophet58.Channel
