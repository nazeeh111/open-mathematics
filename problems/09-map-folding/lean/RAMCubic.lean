import RAMCorrect
import RAMSchedule

/-!
# Cubic time on logarithmic words

The leading constant may depend on the program but not on its input.
The final theorem states the acceptance condition, time, total array
capacity, and word width together for the physical language.
-/
namespace Morgan.Chart.RAM
open ThreeRows.Bounded.Bits

namespace Program

private theorem product {r x D y : Nat} (a : r≤D) (b : x≤D*y) :
    r*(x+4) ≤ D^2*(y+4) := by
  have h : r*(x+4) ≤ D*(D*y+4) := Nat.mul_le_mul a (by omega)
  by_cases z : D=0
  · subst D; simp at h; simpa using h
  apply Nat.le_trans h
  rw [Nat.pow_two,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add]
  omega

private theorem estimate {m L a b c d x y z : Nat}
    (h : m≤L) (i : a≤(L+1)*x) (j : c≤(L+1)*y) (k : d≤(L+1)*z) :
    10+a+(4+L*(b+6))+(3+m*(1+(L+1)*(c+4)+2))+(2+m*(d+4))
      ≤ (L+1)^3*(36+x+b+y+z) := by
  let D := L+1
  have w : 1≤D := by unfold D;omega
  have u : D≤D^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ w
  have v : D^2≤D^3 := by
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_right _ w
  have a1 : a≤D^3*x := Nat.le_trans i (Nat.mul_le_mul_right _ (Nat.le_trans u v))
  have b1 : L*(b+6)≤D^3*(b+6) :=
    Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_succ _) (Nat.le_trans u v))
  have q : D*(c+4) ≤ D^2*(y+4) := product (Nat.le_refl _) j
  have r : m*(1+D*(c+4)+2) ≤ D^3*(y+7) := by
    rw [show D^3 = D*D^2 by rw [Nat.pow_succ,Nat.mul_comm (D^2)],Nat.mul_assoc]
    apply Nat.mul_le_mul (Nat.le_trans h (Nat.le_succ _))
    simp only [Nat.mul_add] at q ⊢
    omega
  have s : m*(d+4) ≤ D^3*(z+4) :=
    Nat.le_trans (product (Nat.le_trans h (Nat.le_succ _)) k)
      (Nat.mul_le_mul_right _ v)
  change 10+a+(4+L*(b+6))+(3+m*(1+D*(c+4)+2))+(2+m*(d+4))
    ≤ D^3*(36+x+b+y+z)
  simp only [Nat.mul_add] at b1 r s ⊢
  omega

def factor (p : Program) :=
  36 + p.check.ticks 0 + (p.sign.ticks 0 + p.update.ticks 0) +
    p.cell.ticks 0 + p.cut.ticks 0

theorem cubic (p : Program) (w : Word) :
    p.schedule w ≤ (span w+1)^3 * p.factor := by
  exact estimate (dim w).1 (p.check.linear _) (p.cell.linear _) (p.cut.linear _)

theorem raw_steps (p : Program) (r : Nat → Nat) (w : Word) :
    (p.executeAll r w).steps ≤ (125*p.factor)*(w.size+1)^3 := by
  have a : (p.executeAll r w).steps ≤ p.schedule w := by
    rw [charge]
    dsimp only
    split
    · exact Nat.le_refl _
    unfold schedule
    omega
  have b : span w+1 ≤ 5*(w.size+1) := by have := (dim w).2;omega
  apply Nat.le_trans a
  apply Nat.le_trans (p.cubic w)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b 3))
  rw [Nat.mul_pow,Nat.mul_right_comm]
  exact Nat.le_refl _

def timed (p : Program) (w : Word) := p.executeAll (Expr.clip (p.bits w)) w

theorem result (p : Program) (w : Word) : (p.timed w).value = p.finite w := by
  rw [timed,charge]
  rfl

theorem prefix_address (p : Program) (r : Nat → Nat) (w : Word) {i : Nat}
    (h : i<span w) :
    let k := (p.prefixRun r w i).value.stored.size
    k=i+1 ∧ k<span w+1 := by
  rw [prefix_cost]
  dsimp only
  rw [sums_size]
  exact ⟨rfl,Nat.succ_lt_succ h⟩

theorem total_space (p : Program) (r : Nat → Nat) (w : Word) :
    let a := (p.prefixRun r w (span w)).value.stored
    let q := (p.chartRun r w a (m w)).value
    a.size + q.size = capacity w := by
  dsimp only
  rw [prefix_cost,chart_cost]
  dsimp only
  rw [sums_size,table_size,capacity,Nat.succ_mul,Nat.add_comm]

/-- A cell at a time. Before the next store, the arrays have exactly
    the completed rows and i cells of the current row. -/
theorem write_address (p : Program) (r : Nat → Nat) (w : Word)
    (v : Array (Flat.Code (span w))) (f : Nat → Run Nat)
    {i j : Nat} (a : i≤span w) (b : j<m w) :
    let q := (p.chartRun r w v j).value
    let z := (emit q f i).value
    z.size = Flat.address (span w) j i ∧
    (span w+1)+z.size < capacity w := by
  have t (o : Flat.Memory) (d : Nat) :
      (emit o f d).value.size=o.size+d := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [emit,Array.size_push,ih,Nat.add_assoc]
  dsimp only
  rw [t,chart_cost]
  dsimp only
  rw [table_size,capacity,Nat.succ_mul]
  have l := Flat.address_lt b a
  unfold Flat.address at l
  exact ⟨rfl,by omega⟩

end Program

/- Evaluating the size analysis on the five fixed trees is a closed
    calculation by the Lean kernel. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem parser_range : parser.peak = ⟨142,2⟩ := by rfl

theorem parser_bits (w : Word) :
    parser.bits w = 2*(w.size+1).log2+10 := by
  rw [Program.bits,parser_range]
  have upper : (142:Nat).log2 < 8 := (Nat.log2_lt (by decide : (142:Nat)≠0)).mpr (by decide)
  have lower : ¬ (142:Nat).log2 < 7 := fun h =>
    (by decide : ¬ (142:Nat) < 2^7) ((Nat.log2_lt (by decide)).mp h)
  change (142:Nat).log2+1+((w.size+1).log2+1)*2=_
  omega

/-- An end-to-end cost theorem in the counted word model. All quantifiers
    range over the original bits, including words of invalid length. -/
theorem recognition :
    ∃ C : Nat, ∀ w : Word,
      ((parser.timed w).value = true ↔ TwoRows.paperLanguage 2 w) ∧
      (parser.timed w).steps ≤ C*(w.size+1)^3 ∧
      Program.capacity w ≤ 15*(w.size+1)^2 ∧
      parser.bits w = 2*(w.size+1).log2+10 ∧
      Program.capacity w < 2^(parser.bits w) := by
  refine ⟨125*parser.factor,fun w => ⟨?_,?_,?_,parser_bits w,?_⟩⟩
  · rw [Program.result,decision]
  · exact parser.raw_steps _ _
  · exact Program.capacity_bound w
  exact (parser.indices w).1

#print axioms parser_range
#print axioms Program.write_address
#print axioms Program.raw_steps
#print axioms recognition
end Morgan.Chart.RAM
