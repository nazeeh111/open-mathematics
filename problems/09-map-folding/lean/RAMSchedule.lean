import RAMSteps

/-!
# The word RAM schedule

The input is a read-only word array of bits with its length. There
are two initially empty, disjoint regions of the indicated capacities.
A push writes at the frontier. The table has a separate read frontier,
which stays fixed until a row ends. Arrays represent contents, so
changing a frontier costs one register operation and copies no data.

The controller has a fixed number of registers. A counted loop uses
one instruction to initialize its index and one to advance and branch.
All arithmetic, select, load, store, and move instructions cost one.
No step reads the accounting counters.
-/
namespace Morgan.Chart.RAM.Program
open ThreeRows.Bounded.Bits

/-- Initialize the sign, offset, first stored sum and loop counter.
    Each iteration narrows the new value, moves the two registers,
    stores the sum, advances the frontier and advances the loop. -/
def prefixRun (p : Program) (r : Nat → Nat) (w : Word) : Nat → Run (Cursor w)
  | 0 => ⟨⟨true,offset w,#[offset w]⟩,4⟩
  | d+1 =>
    let a := p.prefixRun r w d
    let s := a.value.frame d
    let x := p.sign.exec r s
    let y := p.update.exec r s
    let b := narrow (2*span w) y.value
    ⟨⟨x.value,b,a.value.stored.push b⟩,a.steps+(x.steps+y.steps+6)⟩

/-- Initialize the write loop. Each answer costs its instructions
    plus a remainder, a store, and two advances. -/
def emit (q : Flat.Memory) (f : Nat → Run Nat) : Nat → Run Flat.Memory
  | 0 => ⟨q,1⟩
  | i+1 =>
    let a := emit q f i
    let b := f i
    ⟨a.value.push (narrow 63 b.value),a.steps+(b.steps+4)⟩

/-- Initialize the row index and two frontiers. At the end of
    each row expose it to reads and advance the row index. -/
def chartRun (p : Program) (r : Nat → Nat) (w : Word)
    (v : Array (Flat.Code (span w))) : Nat → Run Flat.Memory
  | 0 => ⟨#[],3⟩
  | j+1 =>
    let a := p.chartRun r w v j
    let t := emit a.value
      (fun i => p.cell.exec r (frame w v a.value i j)) (span w+1)
    ⟨t.value,a.steps+(t.steps+2)⟩

/-- Read the input length. Add two, divide by three, then compute
    m, L, L+1 and 2L+1. Those eight instructions precede the initial
    test. Charge one conditional branch and one output instruction.
    The final scan uses the same masked OR loop as the inner scans. -/
def executeAll (p : Program) (r : Nat → Nat) (w : Word) : Run Bool :=
  let a := p.check.exec r (frame w #[] #[] 0 0)
  if a.value then
    let v := p.prefixRun r w (span w)
    let t := p.chartRun r w v.value.stored (m w)
    let z := Run.scanAll (m w)
      (fun i => p.cut.exec r (frame w v.value.stored t.value i 0)) (m w)
    ⟨z.value,10+a.steps+v.steps+t.steps+z.steps⟩
  else ⟨false,10+a.steps⟩

variable (p : Program) (r : Nat → Nat) (w : Word)

theorem prefix_cost (d : Nat) :
    p.prefixRun r w d =
      ⟨p.sums r w d,4+d*(p.sign.ticks 0 + p.update.ticks 0 + 6)⟩ := by
  induction d with
  | zero => simp [prefixRun,sums]
  | succ d ih =>
    simp only [prefixRun,sums,ih,Expr.executes,Expr.straight p.sign,
      Expr.straight p.update,Nat.succ_mul,Nat.add_assoc]

theorem emit_cost (q : Flat.Memory) (f : Nat → Run Nat) (n d : Nat)
    (h : ∀ i, (f i).steps=d) :
    emit q f n = ⟨append q (fun i => narrow 63 (f i).value) n,1+n*(d+4)⟩ := by
  induction n with
  | zero => simp [emit,append]
  | succ n ih => simp only [emit,append,ih,h,Nat.succ_mul,Nat.add_assoc]

theorem chart_cost (v : Array (Flat.Code (span w))) (j : Nat) :
    p.chartRun r w v j =
      ⟨p.table r w v j,3+j*(1+(span w+1)*(p.cell.ticks (span w)+4)+2)⟩ := by
  induction j with
  | zero => simp [chartRun,table]
  | succ j ih =>
    have h (q : Flat.Memory) (i : Nat) :
        (p.cell.exec r (frame w v q i j)).steps=p.cell.ticks (span w) := by
      rw [Expr.executes];rfl
    rw [chartRun,ih]
    dsimp only
    rw [emit_cost _ _ _ _ (h (p.table r w v j))]
    simp only [Expr.executes,table,Nat.succ_mul,Nat.add_assoc]

def schedule (p : Program) (w : Word) :=
  10+p.check.ticks (span w)+
    (4+span w*(p.sign.ticks 0+p.update.ticks 0+6))+
    (3+m w*(1+(span w+1)*(p.cell.ticks (span w)+4)+2))+
    (2+m w*(p.cut.ticks (span w)+4))

theorem charge :
    p.executeAll r w =
      ⟨p.run r w,if p.check.eval r (frame w #[] #[] 0 0)
         then p.schedule w else 10+p.check.ticks (span w)⟩ := by
  rw [executeAll,run,Expr.executes]
  dsimp only
  split
  · rw [prefix_cost]
    dsimp only
    rw [chart_cost]
    dsimp only
    have h (v : Array (Flat.Code (span w))) (q : Flat.Memory) (i : Nat) :
        (p.cut.exec r (frame w v q i 0)).steps=p.cut.ticks (span w) := by
      rw [Expr.executes];rfl
    rw [Run.scan_value,Run.scan_steps _ _ _ _ (h _ _),Nat.min_self]
    simp only [Expr.executes]
    rfl
  rfl

end Morgan.Chart.RAM.Program
