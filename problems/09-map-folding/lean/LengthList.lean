import InputPorts

/-! One uniform description of a clause list for each input
length. The principal input bits are supplied by the cut pairs,
so replacing all input symbols by zeros in the list program is safe. -/
namespace ThreeRows.Bounded.Tableau
open Bits Source Pins

theorem extended {a : Word → Table} (h : Printable reader a) (p : Poly) :
    Printable reader (fun w => extend w.size (p.atN w.size) (a w)) := by
  refine ⟨length_calc.add h.size,?_⟩
  intro Y σ w v i j hi hj
  have len := v.calc length_calc
  have name := bit_id ((poly_calc p len).add hi)
  have initial : DrawLit σ (fun x =>
      (inputKey (p.atN (w x).size) (i x),decide (j x=0))) :=
    ⟨name,Test.toNat ((hj.eq (Calc.k _ 0)).congr (fun x => by simp))⟩
  exact DrawLit.select (hi.lt len) initial (h.entry v (hi.sub len) hj)

variable {X : Type} {a b c : X → Tape}

theorem access_trans (l : Access a b) (r : Access b c) : Access a c := by
  intro k i j d hi hj hd
  have reg (i : Nat) : Calc (state b) (fun x => x.2 i) := ⟨.reg i,fun _ => rfl⟩
  obtain ⟨e,he⟩ := r k (reg 0) (reg 1) (reg 2)
  obtain ⟨z,hz⟩ := l.code e
  let sub : X × (Nat → Nat) → X × (Nat → Nat) := fun x : X × (Nat → Nat) => (x.1,fun u : Nat => match u with
    | 0 => i x
    | 1 => j x
    | _+2 => d x)
  have view : View (state a) (state a) sub := by
    refine ⟨fun _ => rfl,?_⟩
    intro q
    match q with
    | 0 => exact hi
    | 1 => exact hj
    | _+2 => exact hd
  exact (view.code z).congr fun x => (hz (sub x).1 (sub x).2).trans (he (sub x))

def zeroWord (n : Nat) : Word := Array.replicate n false

theorem zero_size (n : Nat) : (zeroWord n).size = n := by simp [zeroWord]

theorem zero_digit (n i : Nat) : digit (zeroWord n) i = 0 := by
  by_cases h : i < n
  · rw [in_range (by rwa [zero_size])]
    simp [zeroWord]
  · unfold digit
    rw [Array.getElem?_eq_none (by rw [zero_size]; omega)]
    rfl

theorem zero_access : Access query (fun w => query (zeroWord w.size)) := by
  intro k i j d hi hj hd
  match k with
  | 0 => exact (Calc.read 0 hi hj hd).congr (fun x => (zero_size x.1.size).symm)
  | 1 => exact (Calc.k _ 0).congr (fun x => (zero_digit x.1.size (i x)).symm)
  | 2 => exact Calc.read 2 hi hj hd
  | _+3 => exact Calc.k _ 0

theorem access_pull (l : Access a b) {Y : Type} (w : Y → X) :
    Access (fun x => a (w x)) (fun x => b (w x)) := by
  intro k i j d hi hj hd
  have reg (i : Nat) : Calc (state a) (fun x => x.2 i) := ⟨.reg i,fun _ => rfl⟩
  obtain ⟨e,he⟩ := l k (reg 0) (reg 1) (reg 2)
  let sub : Y × (Nat → Nat) → X × (Nat → Nat) := fun x : Y × (Nat → Nat) => (w x.1,fun u : Nat => match u with
    | 0 => i x
    | 1 => j x
    | _+2 => d x)
  have view : View (state a) (state (fun x => a (w x))) sub := by
    refine ⟨fun _ => rfl,?_⟩
    intro q
    match q with
    | 0 => exact hi
    | 1 => exact hj
    | _+2 => exact hd
  exact (view.code e).congr fun x => he (sub x)

structure Family (L : Word → Prop) (s : Nat → Input) : Prop where
  length : ∀ n, n ≤ (s n).length
  access : Access query (fun w => formulaTape (s w.size))
  iff : ∀ w, L w ↔ Possible (rename (s w.size)) (sites w)

theorem length_lists {L : Word → Prop} (h : Nondeterministic L) : ∃ s, Family L s := by
  obtain ⟨m,p,hm⟩ := h
  obtain ⟨a,prog,good⟩ := printable_universal m p
  let t := fun n => extend n (p.atN n) (a (zeroWord n))
  let s := fun n => (t n).triples
  refine ⟨s,?_,?_,?_⟩
  · intro n
    simp [s,t,Table.length,extend,join,prefixTable]
  · have atZero := access_pull (extended prog p).access (fun w : Word => zeroWord w.size)
    simp only [zero_size] at atZero
    exact access_trans zero_access atZero
  · intro w
    refine (hm w).trans ((universal_iff m w p).trans ?_)
    apply Iff.trans _ (pin_input w (p.atN w.size) (a (zeroWord w.size)))
    apply exists_congr
    intro v
    have eq := good (zeroWord w.size) v
    simp only [zero_size] at eq
    rw [eq]

end ThreeRows.Bounded.Tableau
