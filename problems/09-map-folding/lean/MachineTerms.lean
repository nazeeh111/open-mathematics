import MachineValues
import MachineTransfer

/-! Composition for arithmetic on two adjacent scratch registers,
control depending on a computed value, and access to either bit track. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine

variable {f g h : State → Nat} {X : Type} {B u : X → Nat} {ρ : X → Bank} {k : Nat}

theorem Works.erase (e : Fresh ρ k) (m : PBound B u) :
    Works B (fun x => (ρ x).set k (u x)) ρ := by
  have a : PBound B (fun x => ((ρ x).set k (u x)).reg k) := by simpa using m
  apply (Works.clear a).congr
  intro x
  rw [Bank.set_twice]
  exact Bank.restore (e x k (Nat.le_refl _))

theorem Realizes.adjust (a : Realizes f) (d : Realizes g) (plus : Bool) :
    Realizes (fun s => TapeMachine.adjust plus (f s) (g s)) := by
  constructor
  · obtain ⟨c,hc⟩ := a.expr
    obtain ⟨r,hr⟩ := d.expr
    refine ⟨.op (if plus then .add else .sub) c r,fun s => ?_⟩
    cases plus <;> simp [Code.val,Op.act,TapeMachine.adjust,hc,hr]
  intro X B ρ k L lim free useL
  let rhs := fun x => f ((ρ x).view L)
  let first := fun x => (ρ x).set k (rhs x)
  let next := fun x => (first x).set (k+1) (g ((first x).view L))
  have h1 : Limited B first := lim.set k (a.expr.bound lim L)
  have h2 : Limited B next := h1.set (k+1) (d.expr.bound h1 L)
  have b := d.compute h1 (free.set (Nat.le_refl k) rhs) useL.next
  have r := Works.adjust plus (Nat.ne_of_lt (Nat.lt_succ_self k)) (h2.reg k) (h2.reg (k+1))
  apply (((a.compute lim free useL).seq b).seq r).congr
  intro x
  have neq : k ≠ k+1 := by omega
  have z := free x (k+1) (by omega)
  simp only [next,first,rhs,Bank.at_set,Bank.off_set neq,Bank.view_set _ useL]
  rw [Bank.commute _ _ _ (Ne.symm neq),Bank.set_twice,Bank.set_twice]
  exact Bank.restore (by rw [Bank.off_set (Ne.symm neq),z])

theorem Realizes.add (a : Realizes f) (d : Realizes g) :
    Realizes (fun s => f s + g s) := a.adjust d true

theorem Realizes.sub (a : Realizes f) (d : Realizes g) :
    Realizes (fun s => f s - g s) := a.adjust d false

theorem Realizes.branch (a : Realizes f) (d : Realizes g) (l : Realizes h) :
    Realizes (fun s => if f s = 0 then g s else h s) := by
  constructor
  · obtain ⟨c,hc⟩ := a.expr
    obtain ⟨r,hr⟩ := d.expr
    obtain ⟨z,hz⟩ := l.expr
    exact ⟨.branch c z r,fun s => by simp [Code.val,hc,hr,hz]⟩
  intro X B ρ k L lim free useL
  have clear := Works.erase free (a.expr.bound lim L)
  have split := Works.zero k (clear.seq (d.compute lim free useL))
    (clear.seq (l.compute lim free useL))
  apply ((a.compute lim free useL).seq split).congr
  intro x
  simp only [Bank.at_set]
  split <;> rfl

theorem Realizes.query (a : Realizes f) (d : Realizes g) (l : Realizes h) (field : Nat) :
    Realizes (fun s => s.tape field (f s) (g s) (h s)) := by
  constructor
  · obtain ⟨c,hc⟩ := a.expr
    obtain ⟨r,hr⟩ := d.expr
    obtain ⟨z,hz⟩ := l.expr
    exact ⟨.read field c r z,fun s => by simp [Code.val,hc,hr,hz]⟩
  intro X B ρ k L lim free useL
  have bit (choice : Bool) :
      Works B ρ (fun x =>
        let w := if choice then (ρ x).cert else (ρ x).input
        (ρ x).set k (Bits.digit w (f ((ρ x).view L)))) := by
    have m := a.expr.bound lim L
    have z := Works.erase free m
    have bound := (lim.set k m).reg k
    have branch := Works.digit choice bound
      (z.seq ((Realizes.kon 1).compute lim free useL))
      (z.seq ((Realizes.kon 0).compute lim free useL))
    apply ((a.compute lim free useL).seq branch).congr
    intro x
    simp only [Bank.at_set,Bank.input_set,Bank.cert_set,Bits.digit]
    cases choice <;> simp only [Bool.false_eq_true,if_false,if_true]
    · cases (ρ x).input[f ((ρ x).view L)]?.getD false <;> rfl
    · cases (ρ x).cert[f ((ρ x).view L)]?.getD false <;> rfl
  match field with
  | 0 => exact Realizes.size.compute lim free useL
  | 1 => exact bit false
  | 2 => exact bit true
  | _+3 => exact (Realizes.kon 0).compute lim free useL

end ThreeRows.Bounded.Tableau.TapeMachine
