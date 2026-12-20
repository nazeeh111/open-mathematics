import Prophet58.ChannelTable

/-! Local composition keeps the intermediate integers of the kernel
checks confined to one time step. -/
namespace Prophet58.Channel

theorem panel_cons {d : Instance} {u : Stage} {v w : Step} {xs : List Step}
    (a : (Step.test d u v && Step.linked d.zone u v w) = true)
    (b : Step.chain d v.dest (w::xs) = true) :
    Step.chain d u (v::w::xs) = true := by
  rw [Step.chain,a,b]
  rfl

theorem panel_last {d : Instance} {u : Stage} {v : Step}
    (a : Step.test d u v = true) : Step.chain d u [v] = true := by
  rw [Step.chain]
  exact a

def Table.frame (b : Table) : Bool :=
  let d := b.meta.task
  b.meta.ok && Step.initial d b.first &&
    Table.bridge d b.first b.steps &&
    Table.finish d b.meta.height b.meta.slope b.steps

theorem Table.assemble {b : Table} (g : b.frame = true)
    (h : Step.chain b.meta.task b.first b.steps = true) :
    b.valid = true := by
  change (b.frame && Step.chain b.meta.task b.first b.steps) = true
  rw [g,h]
  rfl

end Prophet58.Channel
