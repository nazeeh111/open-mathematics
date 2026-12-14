import MachineWitness
import MachineCoding
import MachineArithmetic

/-! Implement a bounded verifier on the same one-tape machines
used for the lower bound. The computation after guessing the
witness is valid for every sequence of later choices. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Bits Block

theorem Realizes.poly {f : State → Nat} (h : Realizes f) (p : Poly) :
    Realizes (fun s => p.atN (f s)) := by
  induction p with
  | const k => exact .kon k
  | id => exact h
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

variable (p : Poly) (c : Code)

theorem prepare_length : Works (fun w : Word => w.size) (fun w => root w #[])
    (fun w => prepare w #[] (p.atN w.size)) := by
  have h : Limited (fun w : Word => w.size) (fun w => root w #[]) :=
    ⟨.id,fun _ => ⟨Nat.le_refl _,fun _ => Nat.zero_le _⟩⟩
  have f : Fresh (fun w : Word => root w #[]) 1 := fun _ _ _ => rfl
  have l : Uses (fun _ => 0) 1 := fun _ => Nat.zero_lt_one
  exact (Realizes.size.poly p).compute h f l

def verdict (w z : Word) := if c.val (initial (tape w z)) = 1 then 1 else 0

def result (w z : Word) := (prepare w z (p.atN w.size)).set 2 (verdict c w z)

theorem verify_tape : Works (fun x : Word × Word => x.1.size)
    (fun x => prepare x.1 x.2 (p.atN x.1.size)) (fun x => result p c x.1 x.2) := by
  have h : Limited (fun x : Word × Word => x.1.size) (fun x => root x.1 x.2) :=
    ⟨.id,fun _ => ⟨Nat.le_refl _,fun _ => Nat.zero_le _⟩⟩
  have f : Fresh (fun x : Word × Word => root x.1 x.2) 1 := fun _ _ _ => rfl
  have l : Uses (fun _ => 0) 2 := fun _ => (by decide : 0 < 2)
  have len := (PBound.var (fun x : Word × Word => x.1.size)).poly p
  exact ((simulate c).eq (Realizes.kon 1)).compute (h.set 1 len)
    (f.set (Nat.le_refl 1) (fun x => p.atN x.1.size)) l

theorem verdict_true {n : Nat} (hn : 2 < n) (w z : Word) :
    present 2 ((result p c w z).start n).see = true ↔ c.val (initial (tape w z)) = 1 := by
  change present 2 ((result p c w z).atCell n 0) = true ↔ _
  simp [present_eq hn,result,verdict]
  split <;> simp_all

def verifies (w : Word) :=
  ∃ z : Word, z.size ≤ p.atN w.size ∧ c.val (initial (tape w z)) = 1

/-- A fixed bit verifier with any polynomial certificate bound
has a polynomial clock in the semi-infinite single-tape model. -/
theorem verifier_machine :
    ∃ (m : Machine) (q : Poly), ∀ w, verifies p c w ↔ m.language q w := by
  obtain ⟨j,pre⟩ := prepare_length p
  obtain ⟨k,post⟩ := verify_tape p c
  let n := j+k+3
  have hn : 2 < n := by unfold n; omega
  obtain ⟨a,v,start⟩ := pre n (by unfold n; omega)
  obtain ⟨g,u,finish⟩ := post n (by unfold n; omega)
  let ctrl := (((tag n).seq a).seq (guess n)).seq g
  obtain ⟨m,hm⟩ := close (cells_finite n) ctrl (raw n) (present 2)
  let q := (((Poly.const 4).add v).add ((.const 4 : Poly).mul p)).add u
  refine ⟨m,q,fun w => ?_⟩
  obtain ⟨d,hd,r⟩ := start w
  change d ≤ v.atN w.size at hd
  let t := 0+(1+d)
  have evaluate (b : Nat → Bool) :
      m.final (m.run w b (q.atN w.size)).state = true ↔
      c.val (initial (tape w (sample b t (p.atN w.size)))) = 1 := by
    let z := sample b t (p.atN w.size)
    obtain ⟨l,hl,done⟩ := finish (w,z)
    have first := tag_origin (n := n) (b := b) (w := w)
    have second := first.seq (r b 1)
    have third := second.seq (write_guess (Nat.lt_trans (by decide : 1 < 2) hn))
    have endAt := third.seq (done b _)
    have bound : 1+d+(4*p.atN w.size+2)+l < q.atN w.size := by
      change l ≤ u.atN w.size at hl
      dsimp only [q,Poly.atN]
      omega
    rw [hm w b _ _ _ endAt bound]
    exact verdict_true p c hn w z
  constructor
  · rintro ⟨z,hz,ok⟩
    obtain ⟨b,e⟩ := sample_tape w z t hz
    exact ⟨b,(evaluate b).mpr (by rwa [e])⟩
  · rintro ⟨b,ok⟩
    exact ⟨_,Nat.le_of_eq sample_size,(evaluate b).mp ok⟩

end ThreeRows.Bounded.Tableau.TapeMachine
