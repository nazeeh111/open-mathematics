import PrinterState
import MachineWriting

/-! Printing all digits of an explicit word, including zero digits.
Register one records the output length and remains unchanged. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine.Printing
open Bits

variable (p : Printer)

theorem writing_limited {X : Type} {w : X → Word} {i : X → Nat}
    (bound : PBound (fun a => (w a).size) i) :
    Limited (fun a => (w a).size) (fun a => writing p (w a) (i a)) := by
  have h : Limited (fun a => (w a).size) (fun a => root (w a) (draft p (w a) (i a))) :=
    ⟨.id,fun _ => ⟨Nat.le_refl _,fun _ => Nat.zero_le _⟩⟩
  have wid := (width_bound p).pull w
  exact ((h.set 1 wid).set 2
    (wid.mono (v := fun x => width p (w x)-i x) (fun _ => Nat.sub_le _ _))).set 3 bound

theorem writing_fresh {X : Type} (w : X → Word) (i : X → Nat) :
    Fresh (fun a => writing p (w a) (i a)) 4 := by
  intro x j hj
  have h1 : j ≠ 1 := by omega
  have h2 : j ≠ 2 := by omega
  have h3 : j ≠ 3 := by omega
  simp [writing,Bank.off_set h1,Bank.off_set h2,Bank.off_set h3,root]

theorem emit_result (w : Word) (i r : Nat) (e : r = (out p w i).toNat) :
    let m := (writing p w i).set 4 r
    let a := (m.append (decide (m.reg 4 ≠ 0))).set 4 0
    let b := a.set 3 (a.reg 3+1)
    b.set 2 (b.reg 2-1) = writing p w (i+1) := by
  have bit : decide (r ≠ 0) = out p w i := by rw [e]; cases out p w i <;> rfl
  simp [writing,Bank.append,root,Bank.set,bit,push_out,Nat.sub_sub]
  funext j
  by_cases h : j = 2
  · simp [h]
  by_cases u : j = 3
  · simp [u]
  by_cases d : j = 4
  · simp [d]
  simp [h,u,d]

theorem next_digit : Works (fun a : LoopIndex (width p) => a.val.1.size)
    (fun a => writing p a.val.1 a.val.2) (fun a => writing p a.val.1 (a.val.2+1)) := by
  let w := fun a : LoopIndex (width p) => a.val.1
  let i := fun a : LoopIndex (width p) => a.val.2
  let m := fun a => writing p (w a) (i a)
  have index : PBound (fun a => (w a).size) i :=
    ((width_bound p).pull w).mono (fun a => Nat.le_of_lt a.property)
  have h : Limited (fun a => (w a).size) m := writing_limited p index
  have addr : Uses locations 4 := by
    rintro (_|j) <;> simp [locations]
  obtain ⟨c,hc⟩ := single_digit p
  have compute := (simulate c).compute h (writing_fresh p w i) addr
  have computed := h.set 4 ((simulate c).expr.bound h locations)
  have write := Works.emit 4 (computed.reg 3) (fun a => draft_size p (w a) (i a))
  let put := fun a => (m a).set 4 (c.val ((m a).view locations))
  let sent := fun a => (put a).append (decide ((put a).reg 4 ≠ 0))
  have sentLimited : Limited (fun a => (w a).size) sent := by
    obtain ⟨v,hv⟩ := computed
    exact ⟨v,hv⟩
  have cleared := sentLimited.set 4 (PBound.kon _ 0)
  have more := cleared.set 3 ((cleared.reg 3).add (PBound.kon _ 1))
  have steps := (((compute.seq write).seq (Works.clear (sentLimited.reg 4))).seq
    (Works.inc (cleared.reg 3))).seq (Works.dec (more.reg 2))
  exact steps.congr (fun a => emit_result p _ _ _ (hc (w a) (i a)))

theorem all_digits : Works (fun x : Word => x.size) (fun x => root x #[])
    (fun x => writing p x (width p x)) := by
  apply (start_print p).seq
  exact Works.repeat (width_bound p) 2 (writing p)
    (fun x i e => by simp [writing]; omega)
    (fun x => by simp [writing]) (next_digit p)

def decode {n : Nat} (c : Cell n) : Option Bool :=
  if present 1 c then some c.guess else none

theorem decode_at {n : Nat} (hn : 1 < n) (w : Word) (i : Nat) :
    decode ((writing p w (width p w)).atCell n i) = (mapWord (p.run (tape w #[])))[i]? := by
  rw [← print_all]
  unfold decode
  rw [present_eq hn]
  by_cases e : i < width p w
  · have eq : i < (draft p w (width p w)).size := by rwa [draft_size]
    simp [writing,Bank.atCell,root,e,eq]
  · rw [Array.getElem?_eq_none (by rw [draft_size]; omega)]
    simp [writing,e]

end ThreeRows.Bounded.Tableau.TapeMachine.Printing
