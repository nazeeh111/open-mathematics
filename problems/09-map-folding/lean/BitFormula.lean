import BitNames
import UniformReduction
import UniformVerifier

/-! Implement every formula query by a bounded calculation on one
array of bits. Finding the first zero gives the name width. Sign
lookup takes one bit, and equality compares all bits individually. -/
namespace ThreeRows.Bounded.Bits
open Source Columns

def source (f : Packed) := tape (encode f) #[]

structure Context (X : Type) where
  data : X → Packed
  reg : X → Nat → Nat

namespace Context
variable {X : Type} (c : Context X)

def st (x : X) : State := ⟨source (c.data x),c.reg x⟩
def more : Context (X × Nat) :=
  ⟨fun x => c.data x.1,fun x => ((c.st x.1).push x.2).reg⟩
abbrev d (x : X) := (c.data x).width
abbrev s (x : X) := (c.data x).src

theorem length : Calc c.st (fun x => (encode (c.data x)).size) :=
  Calc.read 0 (Calc.k c.st 0) (Calc.k c.st 0) (Calc.k c.st 0)

variable {i j a : X → Nat}
theorem read (hi : Calc c.st i) :
    Calc c.st (fun x => digit (encode (c.data x)) (i x)) :=
  Calc.read 1 hi (Calc.k c.st 0) (Calc.k c.st 0)

/-- Count the positions preceding the first zero. Separating this
argument from the concrete encoding keeps the program proof uniform
even in the choice of the bit array. -/
private theorem prefix_program {ρ : X → State} {w : X → Word}
    (n : Calc ρ (fun x => (w x).size))
    (bit : Calc (under ρ) (fun x => digit (w x.1) x.2)) :
    Calc ρ (fun x => sums (fun i =>
      flag (¬ ∃ j, j < i+1 ∧ digit (w x) j = 0)) (w x).size) := by
  have hit := bit.skip.eq (Calc.k _ 0)
  have zero := ((Calc.index ρ).add (Calc.k _ 1)).any
    (f := fun x j => digit (w x.1) j = 0) hit
  exact n.sum
    (f := fun x i => flag (¬ ∃ j, j < i+1 ∧ digit (w x) j = 0)) zero.not

theorem width : Calc c.st c.d := by
  have bit : Calc (under c.st) (fun x => digit (encode (c.data x.1)) x.2) :=
    Calc.read 1 (Calc.index c.st) (Calc.k _ 0) (Calc.k _ 0)
  have u := prefix_program (w := fun x => encode (c.data x)) c.length bit
  exact u.congr (fun x => prefix_count (c.data x))

theorem ell : Calc c.st (fun x => (c.s x).length) :=
  (((c.length.div (c.width.add (Calc.k _ 1))).sub (Calc.k _ 1)).div
     (Calc.k _ 3)).congr (fun x => count (c.data x))

theorem present (hj : Calc c.st j) (ha : Calc c.st a) :
    Test c.st (fun x => j x < (c.s x).length ∧ a x < 3) :=
  (hj.lt c.ell).and (ha.lt (Calc.k _ 3))

theorem atEntry (hj : Calc c.st j) (ha : Calc c.st a) (hi : Calc c.st i) :
    Calc c.st (fun x => digit (encode (c.data x))
        ((c.d x+1)*(3*j x+a x+1)+i x)) :=
  c.read (((c.width.add (Calc.k _ 1)).mul ((((Calc.k _ 3).mul hj).add ha).add
    (Calc.k _ 1))).add hi)

theorem readSign (hj : Calc c.st j) (ha : Calc c.st a) :
    Calc c.st (fun x => (raw (c.s x) (j x) (a x)).2.toNat) :=
  (c.present hj ha).select (c.atEntry hj ha (Calc.k _ 0)) (Calc.k _ 0)
    (fun x h => (sign (c.data x) _ _ h.1 h.2).symm)
    (fun x h => by simp [raw,h])

theorem readName (hj : Calc c.st j) (ha : Calc c.st a) (hi : Calc c.st i) :
    Calc c.st (fun x => ((raw (c.s x) (j x) (a x)).1.testBit (i x)).toNat) := by
  refine ((c.present hj ha).and (hi.lt c.width)).select
    (c.atEntry hj ha (hi.add (Calc.k _ 1))) (Calc.k _ 0) ?_ ?_
  · intro x h
    exact (part (c.data x) _ _ _ h.1.1 h.1.2 h.2).symm
  · intro x h
    by_cases small : i x < c.d x
    · have bad : ¬ (j x < (c.s x).length ∧ a x < 3) := fun e => h ⟨e,small⟩
      simp [raw,bad]
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt small)
      have lt : (raw (c.s x) (j x) (a x)).1 < 2^(i x) :=
        Nat.lt_of_lt_of_le ((c.data x).fits _ _) le
      simp [Nat.testBit_to_div_mod,Nat.div_eq_of_lt lt]

theorem lookup (hj : Calc c.st j) (ha : Calc c.st a) (hi : Calc c.st i) :
    Test c.st (fun x => (names (c.s x))[i x]? = some (raw (c.s x) (j x) (a x)).1) := by
  have valid := hi.lt ((Calc.k _ 3).mul c.ell)
  have left := c.more.readName ((hi.div (Calc.k _ 3)).up)
    ((hi.mod (Calc.k _ 3)).up) (Calc.index c.st)
  have right := c.more.readName hj.up ha.up (Calc.index c.st)
  have same := c.width.all (f := fun x r =>
    ((raw (c.s x) (i x/3) (i x%3)).1.testBit r).toNat =
    ((raw (c.s x) (j x) (a x)).1.testBit r).toNat) (left.eq right)
  exact (valid.and same).congr (fun x => match_iff (c.data x) _ _ _)

end Context

theorem read_formula : Access source (fun x => formulaTape x.src) := by
  let c : Context (Packed × (Nat → Nat)) := ⟨Prod.fst,Prod.snd⟩
  intro field j a i hj ha hi
  match field with
  | 0 => exact c.ell
  | 1 => exact c.readSign hj ha
  | 2 => exact choose _ (c.lookup hj ha hi)
  | _+3 => exact Calc.k c.st 0

theorem print_bits :
    ∃ (p : Printer) (q : Poly), ∀ f : Packed,
      p.cost (source f) ≤ q.atN ((encode f).size+1) ∧
      p.run (source f) = compile f.src ∧
      (p.run (source f)).size ≤ 6300*(4*f.src.length+1)^2 ∧
      (∀ b ∈ p.run (source f), b = 0 ∨ b = 1) ∧
      (satisfiable f.src ↔ accepts (p.run (source f))) := by
  obtain ⟨r,h⟩ := uniform_printer
  obtain ⟨p,hp⟩ := read_formula.printer r
  refine ⟨p,p.bound,fun f => ⟨p.polynomial (small _ _),?_⟩⟩
  rw [hp]
  change r.run (formulaTape f.src) = _ ∧ _
  rw [h]
  exact ⟨rfl,(quadratic _).1,(quadratic _).2,compile_iff _⟩

end ThreeRows.Bounded.Bits
