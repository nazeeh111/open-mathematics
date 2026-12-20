import MachineCompleteness

/-! Tabulate a polynomial number of bits on a deterministic one-tape machine.
Field two now reads the already computed prefix. Out-of-range reads are zero.
The result is a bounded query evaluated after the final append. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine.Adaptive
open Bits Block

variable (p : Printer) (w : Word) (i : Nat)

def width (w : Word) := Printing.width p w

def cellBit (w z : Word) (i : Nat) :=
  p.digit.val ((initial (tape w z)).push i) == 1

def draft (w : Word) : Nat → Word
  | 0 => #[]
  | i+1 =>
    let z := draft w i
    z.push (cellBit p w z i)

def out (w : Word) (i : Nat) := cellBit p w (draft p w i) i

def writing (w : Word) (i : Nat) : Bank :=
  (((root w (draft p w i)).set 1 (width p w)).set 2 (width p w - i)).set 3 i

def locations : Nat → Nat
  | 0 => 3
  | _+1 => 0

theorem draft_size : (draft p w i).size = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [draft,ih]

theorem push_out : (draft p w i).push (out p w i) = draft p w (i+1) := by
  rw [draft]
  rfl

theorem width_bound : PBound (fun x : Word => x.size) (width p) :=
  Printing.width_bound p

theorem start_print : Works (fun x : Word => x.size) (fun x => root x #[])
    (fun x => writing p x 0) := by
  have h : Limited (fun x : Word => x.size) (fun x => root x #[]) :=
    ⟨.id,fun _ => ⟨Nat.le_refl _,fun _ => Nat.zero_le _⟩⟩
  have f : Fresh (fun x : Word => root x #[]) 1 := fun _ _ _ => rfl
  have l : Uses (fun _ => 0) 1 := fun _ => Nat.zero_lt_one
  have a : Works (fun x : Word => x.size) (fun x => root x #[])
      (fun x => prepare x #[] (width p x)) := (simulate p.size).compute h f l
  have bound : PBound (fun x : Word => x.size) (fun x => (prepare x #[] (width p x)).reg 1) := by
    simpa only [prepare,Bank.at_set] using width_bound p
  apply (a.seq (Works.copy (k := 2) bound (fun x => rfl))).congr
  intro x
  have e : draft p x 0 = #[] := Array.eq_empty_of_size_eq_zero (draft_size p x 0)
  have z : (((root x #[]).set 1 (width p x)).set 2 (width p x)).reg 3 = 0 := rfl
  simp only [writing,prepare,Bank.at_set,e,Nat.sub_zero,Bank.restore z]

theorem single_digit : ∃ c : Code, ∀ w i,
    c.val ((writing p w i).view locations) = (out p w i).toNat := by
  refine ⟨.op .eq p.digit (.lit 1),fun x j => ?_⟩
  let v := initial (tape x (draft p x j))
  have r : ((writing p x j).view locations).reg = (v.push j).reg := by
    funext i
    cases i <;> rfl
  have e : (writing p x j).view locations = v.push j := by
    change _ = State.mk v.tape (v.push j).reg
    rw [← r]
    rfl
  rw [e]
  simp only [Code.val,Op.act]
  change (if p.digit.val (v.push j) = 1 then 1 else 0) =
    (p.digit.val (v.push j) == 1).toNat
  split
  · rename_i hit
    rw [hit]
    rfl
  · rename_i ne
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl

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


def result (c : Code) (w : Word) :=
  let z := draft p w (width p w)
  c.val ((initial (tape w z)).push (width p w)) = 1

def finalBank (c : Code) (w : Word) :=
  let m := writing p w (width p w)
  m.set 4 (if c.val (m.view locations) = 1 then 1 else 0)

theorem final_works (c : Code) :
    Works (fun x : Word => x.size) (fun x => root x #[]) (finalBank p c) := by
  apply (all_digits p).seq
  have loc : Uses locations 4 := by rintro (_|j) <;> simp [locations]
  exact ((simulate c).eq (Realizes.kon 1)).compute
    (writing_limited p (w := id) (width_bound p)) (writing_fresh p id _) loc

theorem reads (c : Code) {n : Nat} (hn : 4 < n) (x : Word) :
    present 4 ((finalBank p c x).start n).see = true ↔ result p c x := by
  let j := width p x
  let v := initial (tape x (draft p x j))
  have r : ((writing p x j).view locations).reg = (v.push j).reg := by
    funext i
    cases i <;> rfl
  have e : (writing p x j).view locations = v.push j := by
    change _ = State.mk v.tape (v.push j).reg
    rw [← r]
    rfl
  change present 4 ((finalBank p c x).atCell n 0) = true ↔ c.val (v.push j) = 1
  simp only [present_eq hn,finalBank,Bank.at_set,← e]
  unfold j
  split <;> simp_all

theorem deterministic (c : Code) : Deterministic (result p c) := by
  obtain ⟨k,h⟩ := final_works p c
  let n := k+5
  obtain ⟨a,q,hq⟩ := h n (by unfold n; omega)
  let ctrl := (tag n).seq a
  obtain ⟨alpha⟩ := number (cells_finite n)
  obtain ⟨states⟩ := number (ctrl.finite.maybe.either FiniteList.bit)
  let z : Closed (Cell n) := ⟨locked ctrl,raw n,present 4,alpha,states⟩
  refine ⟨z.machine,q.add (.const 2),?_,fun x => ?_⟩
  · intro s i b
    change z.action (z.labels.read s) (z.alphabet.read i) b = z.action _ _ false
    cases z.labels.read s with
    | inr => rfl
    | inl u => cases u <;> rfl
  obtain ⟨d,hd,run⟩ := hq x
  change d ≤ q.atN x.size at hd
  have path := lock_path ((tag_origin (w := x)).seq (run zeroBits 1))
  have done := z.simulate_path (w := x) path rfl
  have last := z.after_exit done (q.atN x.size-d)
  rw [show 0+(1+d)+1+(q.atN x.size-d) = q.atN x.size+2 by omega] at last
  dsimp only [Poly.atN]
  rw [last]
  refine ⟨z.quiet _ _,?_⟩
  simpa [Closed.machine,Closed.encode,Numbering.correct,z] using
    (reads p c (n := n) (by unfold n; omega) x).symm

#print axioms deterministic
end ThreeRows.Bounded.Tableau.TapeMachine.Adaptive
