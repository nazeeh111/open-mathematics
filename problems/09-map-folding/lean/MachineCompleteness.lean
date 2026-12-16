import TableauProgram
import MachineTransducer

/-! The classification on one-tape machines alone. Both the
deterministic time definition and the transducer require a fixed
point by the polynomial deadline. The nondeterministic definition
tests acceptance at the clock, with one independent choice per step. -/
namespace ThreeRows.Bounded.Tableau
open Bits TapeMachine

def Deterministic (L : Word → Prop) :=
  ∃ (m : Machine) (p : Poly), Fixed m ∧
    ∀ w, let x := m.run w zeroBits (p.atN w.size)
         Quiet m x ∧ (L w ↔ m.final x.state = true)

def ManyOne (L K : Word → Prop) :=
  ∃ f : Word → Word, Prints f ∧ ∀ w, L w ↔ K (f w)

def NPComplete (K : Word → Prop) :=
  Nondeterministic K ∧ ∀ L, Nondeterministic L → ManyOne L K

variable {L K : Word → Prop}

theorem Deterministic.subset (d : Deterministic L) : Nondeterministic L := by
  obtain ⟨m,p,f,h⟩ := d
  refine ⟨m,p,fun w => ?_⟩
  constructor
  · exact fun l => ⟨zeroBits,(h w).2.mp l⟩
  · rintro ⟨b,r⟩
    rw [f.run w b] at r
    exact (h w).2.mpr r

/-- Composition with a returning output block. Allow one extra step
for the last cell of the second machine to have its internal symbol. -/
theorem preimage {f : Word → Word} (print : Produces f)
    (d : Deterministic K) (ok : ∀ w, L w ↔ K (f w)) : Deterministic L := by
  obtain ⟨m,p,_,dec⟩ := d
  obtain ⟨n,a,q,write⟩ := print
  obtain ⟨r,fixR,read⟩ := compose (cells_finite n) a (TapeMachine.raw n) Printing.decode m
  refine ⟨r,(q.add (p.comp q)).add (.const 1),fixR,fun w => ?_⟩
  obtain ⟨t,v,ht,len,good,labels⟩ := write w
  let deadline := q.atN w.size+p.atN (q.atN w.size)
  let delay := deadline-t
  let l := p.atN (f w).size
  have hl : l ≤ p.atN (q.atN w.size) := p.mono len
  have time : t+delay = deadline := by unfold delay deadline; omega
  have enough : l ≤ delay := by unfold delay deadline; omega
  have stop : Quiet m (m.run (f w) zeroBits l) := (dec (f w)).1
  have h := read w (f w) t v good labels
  have bits := (h (delay+1)).1
  rw [← Nat.add_assoc,time,stop.later _ (by omega : l ≤ delay+1)] at bits
  have now := (h delay).2 (by rw [stop.later _ enough]; exact stop)
  rw [time] at now
  dsimp only [Poly.atN]
  rw [Poly.subst]
  exact ⟨now,(ok w).trans ((dec (f w)).2.trans (by rw [bits]))⟩

theorem membership : Nondeterministic foldable := by
  obtain ⟨c,q,h⟩ := verifier
  let a := (Poly.const 2).mul .id
  obtain ⟨m,p,dec⟩ := verifier_machine (a.mul a) c
  refine ⟨m,p,fun w => ?_⟩
  have f := (h w).2
  rw [Nat.pow_two] at f
  exact f.trans (dec w)

/-- Every language given by a polynomially clocked machine has a
deterministic polynomial-time transducer to physical map words. -/
theorem hardness (h : Nondeterministic L) :
    ∃ f : Word → Word, Prints f ∧
      ∀ w, grid (labels (f w)) ∧ (L w ↔ foldable (f w)) := by
  obtain ⟨p,_,run⟩ := all_machines h
  refine ⟨emitted p,printer_machine p,fun w => ?_⟩
  obtain ⟨_,g,e,ok⟩ := run w
  exact ⟨by unfold emitted; rwa [e],ok⟩

theorem np_complete : NPComplete foldable := by
  refine ⟨membership,fun L h => ?_⟩
  obtain ⟨f,print,ok⟩ := hardness h
  exact ⟨f,print,fun w => (ok w).2⟩

theorem polynomial_iff :
    Deterministic foldable ↔ (∀ L, Deterministic L ↔ Nondeterministic L) := by
  constructor
  · intro d L
    refine ⟨Deterministic.subset,fun l => ?_⟩
    obtain ⟨p,_,ok⟩ := all_machines l
    exact preimage (produce p) d (fun w => (ok w).2.2.2)
  · exact fun e => (e _).mpr membership

end ThreeRows.Bounded.Tableau
