import MachineVerifier
import BitLanguage

/-! A deterministic printer may reuse the witness track for the
output. We first erase references to that track from the digit
computation, preserving its value on the intended empty witness. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Bits

theorem ignore_cert :
    Access (fun x : Word × Word => tape x.1 x.2) (fun x => tape x.1 #[]) := by
  intro k f g h a d l
  match k with
  | 0 => exact Calc.read 0 a d l
  | 1 => exact Calc.read 1 a d l
  | 2 =>
    apply (Calc.k _ 0).congr
    intro x
    simp [tape,digit]
  | _+3 => exact Calc.k _ 0

namespace Printing

variable (p : Printer) (w : Word) (i : Nat)

def width (w : Word) := p.size.val (initial (tape w #[]))

def out (w : Word) (i : Nat) := p.digit.val ((initial (tape w #[])).push i) == 1

def draft (w : Word) (i : Nat) : Word := Array.ofFn fun j : Fin i => out p w j.val

def writing (w : Word) (i : Nat) : Bank :=
  (((root w (draft p w i)).set 1 (width p w)).set 2 (width p w - i)).set 3 i

def locations : Nat → Nat
  | 0 => 3
  | _+1 => 0

theorem draft_size : (draft p w i).size = i := by simp [draft]

theorem push_out : (draft p w i).push (out p w i) = draft p w (i+1) := by
  apply Array.ext
  · simp [draft]
  · intro j hj hk
    rw [Array.getElem_push]
    simp only [draft_size]
    split
    · simp [draft]
    · have := (draft_size p w (i+1))
      have : j = i := by omega
      subst j
      simp [draft]

theorem print_all : draft p w (width p w) = mapWord (p.run (tape w #[])) := by
  apply Array.ext
  · simp [draft,mapWord,Printer.run,width]
  · intro j hj hk
    simp [draft,mapWord,Printer.run,out]

theorem width_bound : PBound (fun x : Word => x.size) (width p) := by
  refine ⟨p.size.bound.comp (.add .id (.const 1)),fun x => ?_⟩
  rw [Poly.subst]
  exact Nat.le_trans (p.size.le_cost _) (p.size.polynomial (small x #[]))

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
  obtain ⟨c,hc⟩ := ignore_cert.code p.digit
  refine ⟨.op .eq c (.lit 1),fun x j => ?_⟩
  let v := initial (tape x #[])
  have r : ((writing p x j).view locations).reg = (v.push j).reg := by
    funext i
    cases i <;> rfl
  have t : ((writing p x j).view locations).tape = tape x (draft p x j) := rfl
  have e : c.val ((writing p x j).view locations) = p.digit.val (v.push j) := by
    have a := hc (x,draft p x j) ((v.push j).reg)
    have b : (writing p x j).view locations = ⟨tape x (draft p x j),(v.push j).reg⟩ :=
      by rw [← t,← r]
    rw [b]
    exact a
  simp only [Code.val,Op.act,e]
  change (if p.digit.val (v.push j) = 1 then 1 else 0) =
    (p.digit.val (v.push j) == 1).toNat
  split
  · rename_i hit
    rw [hit]
    rfl
  · rename_i ne
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl

end Printing
end ThreeRows.Bounded.Tableau.TapeMachine
