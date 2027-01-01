import RAMProgram

/-!
# Execution with a word-operation counter

The counter is metainformation. It is never read by the program.
The counted interpreter evaluates all operands, including both inputs
of a select. For a scan it visits every candidate and masks the
out-of-range ones. A counted loop pays for initializing its index and
each advance. The value proofs below remove the padding and identify
this operational semantics with the denotational one.
-/
namespace Morgan.Chart.RAM

structure Run (α : Type) where
  value : α
  steps : Nat

namespace Run

def unary {α β} (f : α → β) (a : Run α) : Run β :=
  ⟨f a.value,a.steps+1⟩

def binary {α β γ} (f : α → β → γ) (a : Run α) (b : Run β) : Run γ :=
  ⟨f a.value b.value,a.steps+b.steps+1⟩

def select {α} (t : Run Bool) (x y : Run α) : Run α :=
  ⟨if t.value then x.value else y.value,t.steps+x.steps+y.steps+1⟩

/-- Reset the Boolean accumulator and counter, then compare the index,
    mask the answer, OR it into the accumulator and advance. -/
def scanAll (k : Nat) (ask : Nat → Run Bool) : Nat → Run Bool
  | 0 => ⟨false,2⟩
  | n+1 =>
    let a := scanAll k ask n
    let b := ask n
    ⟨a.value || (decide (n<k) && b.value),a.steps+(b.steps+4)⟩

theorem scan_value (k : Nat) (ask : Nat → Run Bool) (n : Nat) :
    (scanAll k ask n).value = scan (min k n) (fun i => (ask i).value) := by
  have h : (scanAll k ask n).value =
      scan n (fun i => decide (i<k) && (ask i).value) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [scanAll,ih,scan,List.range_succ,List.any_append,List.any_cons,
        List.any_nil,Bool.or_false]
  rw [h]
  apply Bool.eq_iff_iff.mpr
  simp only [scan_true,Bool.and_eq_true,decide_eq_true_eq]
  apply exists_congr
  intro i
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨by omega,c⟩
  rintro ⟨a,c⟩
  exact ⟨by omega,by omega,c⟩

theorem scan_steps (k : Nat) (ask : Nat → Run Bool) (n d : Nat)
    (h : ∀ i, (ask i).steps=d) : (scanAll k ask n).steps = 2+n*(d+4) := by
  induction n with
  | zero => simp [scanAll]
  | succ n ih => simp only [scanAll,ih,h,Nat.succ_mul,Nat.add_assoc]

end Run

namespace Expr
variable {b : Bool} {α : Type}

/-- Arithmetic instructions reduce their result to a word. Registers
    and memory already contain words. -/
def exec (clip : Nat → Nat) : {b : Bool} → {α : Type} → Expr b α → Frame → Run α
  | _,_,.lit n,_ => ⟨clip n,1⟩
  | _,_,.reg r,s => ⟨r.get s,1⟩
  | _,_,.pos,s => ⟨s.pos,1⟩
  | _,_,.read f x,s => Run.unary (fun i => f.get s i) (exec clip x s)
  | _,_,.op f x y,s =>
    Run.binary (fun i j => clip (f.act i j)) (exec clip x s) (exec clip y s)
  | _,_,.test x,s => Run.unary (fun n => n != 0) (exec clip x s)
  | _,_,.bit x,s => Run.unary Bool.toNat (exec clip x s)
  | _,_,.mux t x y,s => Run.select (exec clip t s) (exec clip x s) (exec clip y s)
  | _,_,.any n f,s =>
    let a := exec clip n s
    let z := Run.scanAll a.value (fun i => exec clip f (s.atIndex i)) (span s.w+1)
    ⟨z.value,a.steps+z.steps⟩

theorem executes (clip : Nat → Nat) (e : Expr b α) (s : Frame) :
    e.exec clip s = ⟨e.eval clip s,e.ticks (span s.w)⟩ := by
  induction e generalizing s with
  | any n f ih ig =>
    simp only [exec,ih,ig,eval,ticks,Run.scan_value]
    have t : ∀ i, (Run.mk (f.eval clip (s.atIndex i)) (f.ticks (span (s.atIndex i).w))).steps =
       f.ticks (span s.w) := fun _ => rfl
    rw [Run.scan_steps _ _ _ _ t,Nat.add_assoc]
  | _ => simp only [exec, *,Run.unary,Run.binary,Run.select,ticks,eval]

end Expr
end Morgan.Chart.RAM
