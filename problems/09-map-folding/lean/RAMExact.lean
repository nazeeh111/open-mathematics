import RAMCubic

/-!
# An explicit operation count for the padded instruction sequence

This is a deliberately literal expansion of the rules. The ordinary
implementation can stop early and share subexpressions. Its scheduled
candidate count in ExactVisits is a different quantity.
-/
namespace Morgan.Chart.RAM
open ThreeRows.Bounded.Bits Packed

/-- A block has no nested scan. Its cost is affine in the length L
    of the doubled boundary. The identity avoids truncated subtraction. -/
theorem Expr.affine {b : Bool} {α : Type} (e : Expr b α) (L : Nat) :
    e.ticks L + L * e.ticks 0 = e.ticks 0 + L * e.ticks 1 := by
  induction e with
  | any x y =>
    simp only [ticks,straight x L,straight y L,straight x 1,straight y 1,
      Nat.add_mul,Nat.mul_add,Nat.zero_mul,Nat.one_mul]
    omega
  | _ => simp only [ticks,Nat.mul_add,Nat.mul_one] <;> omega

private theorem linear {b : Bool} {α : Type} (e : Expr b α) (L a c : Nat)
    (z : e.ticks 0 = a) (o : e.ticks 1 = a+c) : e.ticks L = a+c*L := by
  have h := e.affine L
  rw [z,o,Nat.mul_add,Nat.mul_comm L c] at h
  omega

/- These are evaluations of fixed syntax trees, independent of the map. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem block_counts (L : Nat) :
    parser.check.ticks L = 121+81*L ∧
    parser.sign.ticks 0 = 1194 ∧
    parser.update.ticks 0 = 3574 ∧
    parser.cell.ticks L = 48073+32130*L ∧
    parser.cut.ticks L = 2367+1566*L :=
  ⟨linear _ _ _ _ rfl rfl,rfl,rfl,linear _ _ _ _ rfl rfl,linear _ _ _ _ rfl rfl⟩

def full (n : Nat) := 1028160*n^3 + 654184*n^2 + 120322*n + 140

private theorem collect (n : Nat) :
    let m := 2*n
    let L := 2*m
    10+(121+81*L)+(4+L*(1194+3574+6))+
      (3+m*(1+(L+1)*(48073+32130*L+4)+2))+
      (2+m*(2367+1566*L+4)) = full n := by
  dsimp only
  simp only [full,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.mul_add,
    Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  simp only [←Nat.mul_assoc]
  omega

theorem count (w : Word) :
    (parser.timed w).steps =
      if localTest w then full (columns w) else 131+324*columns w := by
  have eq : parser.check.eval (Expr.clip (parser.bits w)) (frame w #[] #[] 0 0) =
      localTest w := by
    rw [parser.execute w parser.check (parser.blocks w).1 _
      (frame_room w _ _ (by omega) (by omega)) rfl]
    exact Passes.local_eq _
  obtain ⟨a,b,c,d,e⟩ := block_counts (span w)
  rw [Program.timed,Program.charge,eq]
  split
  · simp only [Program.schedule,a,b,c,d,e]
    exact collect (columns w)
  change 10+parser.check.ticks (span w) = _
  rw [a,span]
  omega

#print axioms block_counts
#print axioms count
end Morgan.Chart.RAM
