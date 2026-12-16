import MachineChain
import PrinterLoop

/-! A deterministic transducer produces the complete output word,
returns to the left end and halts. Each cell has one output track
with three possible symbols, including the blank beyond the output. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Block Bits

variable {A : Type}

def locked (p : Block A) : Block A :=
  {p with step := fun s a _ => p.step s a false}

theorem lock_path {p : Block A} {t u : Nat} {s e : Option p.Q} {x y : Head A}
    (r : Path p zeroBits t s x u e y) :
    Path (locked p) zeroBits t s x u e y := by
  induction r with
  | stop => exact .stop
  | @go _ k _ _ _ _ _ _ h _ ih => exact .go (p := locked p) (s := k) h ih

def Prints (f : Word → Word) :=
  ∃ (m : Machine) (p : Poly) (out : Fin m.alphabet → Option Bool), Fixed m ∧
    ∀ w, let y := m.run w zeroBits (p.atN w.size)
         Quiet m y ∧ y.pos = 0 ∧ (f w).size ≤ p.atN w.size ∧
           ∀ j, out (y.tape j) = (f w)[j]?

def Produces (f : Word → Word) :=
  ∃ (n : Nat) (p : Block (Cell n)) (q : Poly), ∀ w,
    ∃ (d : Nat) (v : Nat → Cell n), d ≤ q.atN w.size ∧ (f w).size ≤ q.atN w.size ∧
      Executes p zeroBits 0 ⟨0,fun i => raw n w[i]?⟩ d ⟨0,v⟩ ∧
      ∀ j, Printing.decode (v j) = (f w)[j]?

theorem Closed.quiet (z : Closed A) (v : Bool) (x : Head A) :
    Quiet z.machine (z.encode (.inr v) x) := by
  simp only [Quiet,machine,encode,Numbering.correct,action]

theorem Produces.prints {f : Word → Word} (h : Produces f) : Prints f := by
  obtain ⟨n,p,q,run⟩ := h
  obtain ⟨a⟩ := number (cells_finite n)
  obtain ⟨l⟩ := number (p.finite.maybe.either FiniteList.bit)
  let z : Closed (Cell n) := ⟨locked p,raw n,fun _ => true,a,l⟩
  refine ⟨z.machine,q.add (.const 1),fun i => Printing.decode (z.alphabet.read i),?_,?_⟩
  · intro s i b
    change z.action (z.labels.read s) (z.alphabet.read i) b = z.action _ _ false
    cases z.labels.read s with
    | inr => rfl
    | inl u => cases u <;> rfl
  · intro w
    obtain ⟨d,v,hd,len,tape,ok⟩ := run w
    have path := lock_path tape
    have done := z.simulate_path (w := w) path rfl
    have a' := z.after_exit done (q.atN w.size-d)
    rw [show 0+d+1+(q.atN w.size-d) = q.atN w.size+1 by omega] at a'
    dsimp only [Poly.atN]
    rw [a']
    refine ⟨z.quiet _ _,rfl,Nat.le_trans len (Nat.le_succ _),fun i => ?_⟩
    simp only [Closed.encode,Numbering.correct,ok]

def emitted (p : Printer) (w : Word) := mapWord (p.run (tape w #[]))

theorem produce (p : Printer) : Produces (emitted p) := by
  obtain ⟨k,h⟩ := Printing.all_digits p
  let n := k+2
  obtain ⟨a,q,hq⟩ := h n (by unfold n; omega)
  obtain ⟨r,hr⟩ := Printing.width_bound p
  refine ⟨n,(tag n).seq a,((Poly.const 1).add q).add r,fun w => ?_⟩
  obtain ⟨d,hd,c⟩ := hq w
  have e : (emitted p w).size = Printing.width p w := by
    rw [emitted,← Printing.print_all,Printing.draft_size]
  have bound : Printing.width p w ≤ r.atN w.size := hr w
  change d ≤ q.atN w.size at hd
  exact ⟨1+d,_,by dsimp [Poly.atN]; omega,by dsimp [Poly.atN]; omega,
    (tag_origin (w := w)).seq (c zeroBits 1),
    Printing.decode_at p (by unfold n; omega) w⟩

theorem printer_machine (p : Printer) : Prints (emitted p) := (produce p).prints

end ThreeRows.Bounded.Tableau.TapeMachine
