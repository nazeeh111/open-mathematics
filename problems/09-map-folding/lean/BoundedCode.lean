import ColumnLengths

/-!
A uniform expression language for producing the explicit output word.
There is no instruction for calling a Lean function. Input access is
through a read-only table. The reduction queries the clause count, a
sign, and equality of two names in the input. The verifier reads
lengths and entries of the two arrays, with out-of-range values clipped.

The cost includes each subexpression's result value, each instruction
and each loop iteration. Both branches of a conditional are counted.
-/
namespace ThreeRows.Bounded
open Columns

abbrev Tape := Nat → Nat → Nat → Nat → Nat

structure State where
  tape : Tape
  reg : Nat → Nat

def initial (a : Tape) : State := ⟨a, fun _ => 0⟩

def State.push (s : State) (k : Nat) : State :=
  ⟨s.tape,fun i => match i with | 0 => k | j+1 => s.reg j⟩

def Small (s : State) (b : Nat) :=
  (∀ f x y z, s.tape f x y z ≤ b) ∧ ∀ i, s.reg i ≤ b

theorem Small.push {s b} (h : Small s b) {i n} (hi : i < n) :
    Small (s.push i) (b+n) := by
  constructor
  · exact fun f x y z => Nat.le_trans (h.1 f x y z) (Nat.le_add_right _ _)
  · intro k
    cases k with
    | zero => change i ≤ _; omega
    | succ k => exact Nat.le_trans (h.2 k) (Nat.le_add_right _ _)

inductive Op
  | add | sub | mul | div | mod | eq | lt

def Op.act : Op → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .eq, a, b => if a = b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0

theorem Op.bound (op : Op) (a b : Nat) :
    op.act a b ≤ 1 + a + b + a*b := by
  have := Nat.div_le_self a b
  have := Nat.mod_le a b
  cases op <;> simp only [act] <;> first | omega | (split <;> omega)

/-- The body of a sum receives its index in register zero.
Previous register values are shifted up by one. -/
inductive Code
  | lit (n : Nat)
  | reg (i : Nat)
  | read (field : Nat) (x y z : Code)
  | op (f : Op) (x y : Code)
  | branch (test yes no : Code)
  | sum (limit body : Code)

def Code.val : Code → State → Nat
  | .lit n, _ => n
  | .reg i, s => s.reg i
  | .read f x y z, s => s.tape f (x.val s) (y.val s) (z.val s)
  | .op f x y, s => f.act (x.val s) (y.val s)
  | .branch t x y, s => if t.val s = 0 then y.val s else x.val s
  | .sum n f, s => sums (fun i => f.val (s.push i)) (n.val s)

def Code.cost : Code → State → Nat
  | .lit n, _ => 1 + n
  | .reg i, s => 1 + s.reg i
  | .read f x y z, s =>
    1 + s.tape f (x.val s) (y.val s) (z.val s) + x.cost s + y.cost s + z.cost s
  | .op f x y, s => 1 + f.act (x.val s) (y.val s) + x.cost s + y.cost s
  | .branch t x y, s =>
    1 + (if t.val s = 0 then y.val s else x.val s) + t.cost s + x.cost s + y.cost s
  | .sum n f, s =>
    1 + n.cost s + sums (fun i => 1 + f.val (s.push i) + f.cost (s.push i)) (n.val s)

theorem sums_mono {u v : Nat → Nat} (n : Nat)
    (h : ∀ i, i < n → u i ≤ v i) : sums u n ≤ sums v n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sums,sums]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sums_bound {u : Nat → Nat} {m n : Nat}
    (h : ∀ i, i < n → u i ≤ m) : sums u n ≤ n*m := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    rw [sums,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem Code.le_cost (e : Code) (s : State) : e.val s ≤ e.cost s := by
  cases e with
  | sum n f =>
    rw [val,cost]
    refine Nat.le_trans (sums_mono _ ?_) (Nat.le_add_left _ _)
    intros
    omega
  | _ => simp only [val,cost]; omega

/-- Polynomials with nonnegative integer coefficients. -/
inductive Poly
  | const (n : Nat)
  | id
  | add (p q : Poly)
  | mul (p q : Poly)

def Poly.atN : Poly → Nat → Nat
  | .const n, _ => n
  | .id, x => x
  | .add p q, x => p.atN x + q.atN x
  | .mul p q, x => p.atN x * q.atN x

def Poly.comp : Poly → Poly → Poly
  | .const n, _ => .const n
  | .id, r => r
  | .add p q, r => .add (p.comp r) (q.comp r)
  | .mul p q, r => .mul (p.comp r) (q.comp r)

theorem Poly.subst (p q : Poly) (n : Nat) :
    (p.comp q).atN n = p.atN (q.atN n) := by
  induction p <;> simp_all [comp,atN]

theorem Poly.mono (p : Poly) {m n : Nat} (h : m ≤ n) : p.atN m ≤ p.atN n := by
  induction p with
  | const _ => exact Nat.le_refl _
  | id => exact h
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b

open Poly in
def Code.bound : Code → Poly
  | .lit n => const (1+n)
  | .reg _ => add (const 1) id
  | .read _ x y z => add (add (add (add (const 1) id) x.bound) y.bound) z.bound
  | .op _ x y =>
    add (add (const 2) (mul (const 2) (add x.bound y.bound))) (mul x.bound y.bound)
  | .branch t x y =>
    add (add (const 1) t.bound) (mul (const 2) (add x.bound y.bound))
  | .sum n f =>
    let q := f.bound.comp (add id n.bound)
    add (add (const 1) n.bound) (mul n.bound (add (const 1) (mul (const 2) q)))

theorem Code.polynomial (e : Code) {s b} (h : Small s b) :
    e.cost s ≤ e.bound.atN b := by
  induction e generalizing s b with
  | lit n => exact Nat.le_refl _
  | reg i => exact Nat.add_le_add_left (h.2 i) _
  | read k x y z a d c =>
    simp only [cost,bound,Poly.atN]
    have := h.1 k (x.val s) (y.val s) (z.val s)
    specialize a h; specialize d h; specialize c h
    omega
  | op f x y a d =>
    simp only [cost,bound,Poly.atN]
    specialize a h; specialize d h
    have i := x.le_cost s
    have j := y.le_cost s
    have := f.bound (x.val s) (y.val s)
    have := Nat.mul_le_mul (Nat.le_trans i a) (Nat.le_trans j d)
    omega
  | branch t x y u a d =>
    simp only [cost,bound,Poly.atN]
    specialize u h; specialize a h; specialize d h
    have i := x.le_cost s
    have j := y.le_cost s
    split <;> omega
  | sum n f a d =>
    simp only [cost,bound,Poly.atN,Poly.subst]
    specialize a h
    have top := Nat.le_trans (n.le_cost s) a
    apply Nat.add_le_add (Nat.add_le_add_left a _)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ top)
    apply sums_bound
    intro i hi
    have r := d (h.push (Nat.lt_of_lt_of_le hi top))
    have := f.le_cost (s.push i)
    omega

structure Printer where
  size : Code
  digit : Code

def Printer.run (p : Printer) (a : Tape) :=
  let s := initial a
  Array.ofFn (fun i : Fin (p.size.val s) => p.digit.val (s.push i.val))

def Printer.cost (p : Printer) (a : Tape) :=
  let s := initial a
  p.size.cost s + sums (fun i => 1 + p.digit.cost (s.push i)) (p.size.val s)

open Poly in
def Printer.bound (p : Printer) :=
  add p.size.bound (mul p.size.bound
    (add (const 1) (p.digit.bound.comp (add id p.size.bound))))

theorem Printer.polynomial (p : Printer) {a b} (h : Small (initial a) b) :
    p.cost a ≤ p.bound.atN b := by
  simp only [cost,bound,Poly.atN,Poly.subst]
  have h' := p.size.polynomial h
  have top := Nat.le_trans (p.size.le_cost _) h'
  apply Nat.add_le_add h'
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ top)
  apply sums_bound
  intro i hi
  exact Nat.add_le_add_left (p.digit.polynomial (h.push (Nat.lt_of_lt_of_le hi top))) _

end ThreeRows.Bounded
