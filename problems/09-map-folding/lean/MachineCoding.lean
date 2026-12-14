import MachineBlocks

/-! Closing a control block. The exit tests the indicated bit at
the head. One more step reaches the corresponding absorbing state.
Both states and tape symbols are numbered by finite ordinals. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Block Bits

structure Numbering (A : Type) where
  count : Nat
  code : A → Fin count
  read : Fin count → A
  correct : ∀ a, read (code a) = a

variable {A : Type}

theorem number (h : FiniteList A) : Nonempty (Numbering A) := by
  obtain ⟨l,hl⟩ := h
  have mem (a : A) : ∃ i : Fin l.length, l.get i = a := List.mem_iff_get.mp (hl a)
  exact ⟨l.length,fun a => Classical.choose (mem a),l.get,
    fun a => Classical.choose_spec (mem a)⟩

structure Closed (A : Type) where
  block : Block A
  input : Option Bool → A
  accept : A → Bool
  alphabet : Numbering A
  labels : Numbering (Sum (Option block.Q) Bool)

namespace Closed
variable (z : Closed A)

abbrev Tag (z : Closed A) := Sum (Option z.block.Q) Bool

def action (s : z.Tag) (a : A) (b : Bool) : Instruction z.labels.count z.alphabet.count :=
  match s with
  | .inl (some k) =>
    let m := z.block.step k a b
    ⟨z.labels.code (.inl m.next),z.alphabet.code m.write,m.way⟩
  | .inl none => ⟨z.labels.code (.inr (z.accept a)),z.alphabet.code a,.stay⟩
  | .inr v => ⟨z.labels.code (.inr v),z.alphabet.code a,.stay⟩

def machine : Machine where
  states := z.labels.count
  alphabet := z.alphabet.count
  start := z.labels.code (.inl (some z.block.start))
  initial a := z.alphabet.code (z.input a)
  step s a b := z.action (z.labels.read s) (z.alphabet.read a) b
  final s := match z.labels.read s with
    | .inl _ => false
    | .inr v => v

def encode (s : z.Tag) (x : Head A) : Config z.machine :=
  ⟨x.pos,z.labels.code s,fun i => z.alphabet.code (x.cells i)⟩

theorem advance (s : z.Tag) (x : Head A) (b : Bool) :
    let m := z.action s x.see b
    z.machine.advance (z.encode s x) b =
      ⟨move m.way x.pos,m.target,fun j => if j = x.pos then m.write
        else z.alphabet.code (x.cells j)⟩ := by
  simp only [Machine.advance,machine,encode,Numbering.correct,Head.see]

theorem encode_step {k : z.block.Q} {x y : Head A} {b : Bool} {r : Option z.block.Q}
    (h : z.block.tick k x b = (r,y)) :
    z.machine.advance (z.encode (.inl (some k)) x) b = z.encode (.inl r) y := by
  simp only [tick,Prod.mk.injEq] at h
  rw [z.advance,← h.1,← h.2]
  simp only [action,encode,Head.change,Config.mk.injEq,true_and]
  funext i
  split <;> rfl

theorem halt (s : z.Tag) (x : Head A) (b : Bool) (v : Bool)
    (e : s = .inl none ∧ v = z.accept x.see ∨ s = .inr v) :
    z.machine.advance (z.encode s x) b = z.encode (.inr v) x := by
  rw [z.advance]
  rcases e with ⟨rfl,rfl⟩|rfl <;>
    simp only [action,encode,Head.see,move,Config.mk.injEq,true_and] <;>
    funext i <;> split <;> simp_all

variable {w : Word} {b : Nat → Bool} {t u : Nat} {s e : Option z.block.Q} {x y : Head A}

theorem simulate_path (h : Path z.block b t s x u e y)
    (a : z.machine.run w b t = z.encode (.inl s) x) :
    z.machine.run w b u = z.encode (.inl e) y := by
  induction h with
  | stop => exact a
  | go step _ ih =>
    apply ih
    rw [Machine.run,a]
    exact z.encode_step step

theorem after_exit (h : z.machine.run w b t = z.encode (.inl none) x) (i : Nat) :
    z.machine.run w b (t+1+i) = z.encode (.inr (z.accept x.see)) x := by
  induction i with
  | zero =>
    rw [Nat.add_zero,Machine.run,h]
    exact z.halt _ _ _ _ (.inl ⟨rfl,rfl⟩)
  | succ i ih =>
    rw [Nat.add_succ,Machine.run,ih]
    exact z.halt _ _ _ _ (.inr rfl)

theorem final (h : Executes z.block b 0 ⟨0,fun i => z.input w[i]?⟩ t y) (le : t < u) :
    z.machine.final (z.machine.run w b u).state = z.accept y.see := by
  have e := z.simulate_path (w := w) h rfl
  have r := z.after_exit e (u-(t+1))
  rw [show 0+t+1+(u-(t+1)) = u by omega] at r
  rw [r]
  simp only [machine,encode,Numbering.correct]

end Closed

theorem close (finite : FiniteList A) (p : Block A) (input : Option Bool → A)
    (accept : A → Bool) :
    ∃ m : Machine, ∀ w b t u y,
      Executes p b 0 ⟨0,fun i => input w[i]?⟩ t y → t < u →
      m.final (m.run w b u).state = accept y.see := by
  obtain ⟨l⟩ := number (p.finite.maybe.either FiniteList.bit)
  obtain ⟨a⟩ := number finite
  let z : Closed A := ⟨p,input,accept,a,l⟩
  exact ⟨z.machine,fun _ _ _ _ _ => z.final⟩

end ThreeRows.Bounded.Tableau.TapeMachine
