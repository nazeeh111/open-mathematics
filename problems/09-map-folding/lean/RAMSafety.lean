import RAMCubic

/-!
# Safety even for the padded scan

An arithmetic instruction is safe if its untruncated result can be
stored. Here we visit *all* children of a select and all L+1 iterations
of each loop, including the iterations whose answer will be masked.
This is stronger than preservation of the final output.
-/
namespace Morgan.Chart.RAM
namespace Expr

def safe (d : Nat) : {c : Bool} → {α : Type} → Expr c α → Frame → Prop
  | _,_,.lit a,_ => a < 2^d
  | _,_,.reg r,s => r.get s < 2^d
  | _,_,.pos,_ => True
  | _,_,.read f i,s => i.safe d s ∧ f.get s (i.run s) < 2^d
  | _,_,.op f x y,s =>
    x.safe d s ∧ y.safe d s ∧ f.act (x.run s) (y.run s) < 2^d
  | _,_,.test x,s => x.safe d s
  | _,_,.bit x,s => x.safe d s ∧ (x.run s).toNat < 2^d
  | _,_,.mux t x y,s => t.safe d s ∧ x.safe d s ∧ y.safe d s
  | _,_,.any n f,s =>
    n.safe d s ∧ ∀ k, k≤span s.w → f.safe d (s.atIndex k)

theorem no_overflow {c : Bool} {α : Type} (e : Expr c α) (s : Frame) {d : Nat}
    (r : Window s) (u : Program.Covers s.w.size (2^d) e.peak) :
    e.safe d s := by
  induction e generalizing s with
  | lit n =>
    simpa only [Program.Covers,peak,Bound.atSize,Nat.pow_zero,Nat.mul_one,safe] using u
  | reg a => exact Nat.lt_of_le_of_lt (a.small r) u
  | pos => trivial
  | read f i ih =>
    rw [peak] at u
    obtain ⟨a,t⟩ := Program.split u
    exact ⟨ih s r t,Nat.lt_of_le_of_lt (f.small s (i.run s)) a⟩
  | op f x y ihx ihy =>
    rw [peak] at u
    obtain ⟨a,t⟩ := Program.split u
    obtain ⟨l,h⟩ := Program.split t
    have b := (x.precise s r l).2 rfl
    have g := (y.precise s r h).2 rfl
    refine ⟨ihx s r l,ihy s r h,?_⟩
    exact Nat.lt_of_le_of_lt (Bound.op_bound (Nat.succ_pos _) f b g) a
  | test x ih =>
    rw [peak] at u
    exact ih s r (Program.split u).2
  | bit x ih =>
    rw [peak] at u
    obtain ⟨a,t⟩ := Program.split u
    have h : 1 < 2^d := by
      simpa only [Program.Covers,Bound.atSize,Bound.bit,Nat.pow_zero,Nat.mul_one] using a
    exact ⟨ih s r t,Nat.lt_of_le_of_lt (Bool.toNat_le _) h⟩
  | mux t x y iht ihx ihy =>
    rw [peak] at u
    obtain ⟨a,b⟩ := Program.split u
    obtain ⟨l,h⟩ := Program.split b
    exact ⟨iht s r a,ihx s r l,ihy s r h⟩
  | any n f ihn ihf =>
    rw [peak] at u
    obtain ⟨a,b⟩ := Program.split (Program.split u).2
    exact ⟨ihn s r a,fun k h => ihf (s.atIndex k) (r.index h) b⟩

end Expr

theorem all_blocks (p : Program) (s : Frame) (h : Window s) :
    let d := p.bits s.w
    p.check.safe d s ∧ p.sign.safe d s ∧ p.update.safe d s ∧
      p.cell.safe d s ∧ p.cut.safe d s := by
  obtain ⟨c,x,y,t,z⟩ := p.blocks s.w
  exact ⟨p.check.no_overflow s h c,p.sign.no_overflow s h x,p.update.no_overflow s h y,
    p.cell.no_overflow s h t,p.cut.no_overflow s h z⟩

#print axioms all_blocks
end Morgan.Chart.RAM
