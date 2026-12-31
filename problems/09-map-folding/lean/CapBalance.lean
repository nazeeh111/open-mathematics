import PulseWork
import WordEdits

/-! Signed balance is a function of the word, so a bounded cap
needs no balance digit. No such assertion is made at the exterior. -/
namespace Morgan.DiskWords
open Sweep

variable {p : Bool} {s t : Int} {x y : Word}

theorem flow_back (w : Word) (p : Bool) : flow (run p w) w.reverse = flow p w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons,flow_app,show run p (a::w) = run (step p a) w from rfl,
      ih,run_inv,flow,flow,flow]
    have h : unit (step p a) a=unit p a := by
      by_cases l : a<2 <;> simp [unit,step,l]
    rw [h];omega

theorem Cap.charge (c : Cap x s) : flow true x= -s := by
  induction c with
  | leaf => rfl
  | @skip w s b a m ih =>
    rw [flow_app,a.endSign,ih]
    simp [flow,unit,m];omega
  | @pass w b a m ih =>
    have t : step true b=true := by simp [step,m]
    rw [flow,t,flow_app,a.endSign,ih]
    simp [flow,unit,m];omega
  | @split x y s a b ih jh =>
    rw [flow_app,a.endSign,ih,flow]
    change -s+(0+flow true y)=_
    rw [jh];omega
  | @raise x y s a b ih jh =>
    rw [flow]
    change 0+flow false (x.reverse++y)=_
    rw [flow_app,run_back a.endSign,← a.endSign,flow_back,ih,jh];omega
  | @lower x y s a b ih jh =>
    rw [flow_app,flow_app,a.endSign,ih,← b.endSign,flow_back,jh]
    simp [flow,unit]

theorem Cap.unique_balance (a : Cap x s) (b : Cap x t) : s=t := by
  have := a.charge;have := b.charge;omega

theorem Cap.zero (a : Cap x s) : Cap x 0 ↔ flow true x=0 := by
  constructor
  · intro h;simpa using h.charge
  intro h
  have := a.charge
  rwa [show (0:Int)=s by omega]

theorem Cap.opposite_charge (a : Cap x s) (b : Cap y t) :
    t= -s ↔ flow true x+flow true y=0 := by
  rw [a.charge,b.charge];omega

#print axioms Cap.charge
#print axioms Cap.unique_balance
end Morgan.DiskWords
