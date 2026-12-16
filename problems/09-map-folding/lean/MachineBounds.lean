import MachineRegisters

/-! Polynomial time uniformly over indexed inputs. The choice of
control and its bound precedes the input. It only requires a fixed
finite number of register tracks, and works with more unused tracks. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Block

variable {X Y : Type} {B : X → Nat} {u v : X → Nat}
variable {f g h : X → Bank} {k j : Nat}

def PBound (B u : X → Nat) := ∃ p : Poly, ∀ x, u x ≤ p.atN (B x)

theorem PBound.var (B : X → Nat) : PBound B B := ⟨.id,fun _ => Nat.le_refl _⟩
theorem PBound.kon (B : X → Nat) (k : Nat) : PBound B (fun _ => k) :=
  ⟨.const k,fun _ => Nat.le_refl _⟩

theorem PBound.add (a : PBound B u) (d : PBound B v) :
    PBound B (fun x => u x + v x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := d
  exact ⟨p.add q,fun x => Nat.add_le_add (hp x) (hq x)⟩

theorem PBound.mul (a : PBound B u) (d : PBound B v) :
    PBound B (fun x => u x * v x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := d
  exact ⟨p.mul q,fun x => Nat.mul_le_mul (hp x) (hq x)⟩

theorem PBound.mono (a : PBound B u) (e : ∀ x, v x ≤ u x) : PBound B v := by
  obtain ⟨p,hp⟩ := a
  exact ⟨p,fun x => Nat.le_trans (e x) (hp x)⟩

theorem PBound.pull (a : PBound B u) (w : Y → X) :
    PBound (fun y => B (w y)) (fun y => u (w y)) := by
  obtain ⟨p,hp⟩ := a
  exact ⟨p,fun y => hp (w y)⟩

theorem PBound.poly (a : PBound B u) (q : Poly) :
    PBound B (fun x => q.atN (u x)) := by
  obtain ⟨p,hp⟩ := a
  exact ⟨q.comp p,fun x => by rw [Poly.subst]; exact q.mono (hp x)⟩

def Works (B : X → Nat) (f g : X → Bank) :=
  ∃ k, ∀ n, k ≤ n → ∃ (p : Block (Cell n)) (q : Poly), ∀ x, ∃ d, d ≤ q.atN (B x) ∧
    ∀ b t, Executes p b t ((f x).start n) d ((g x).start n)

theorem Works.of_steps (h : PBound B u) (k : Nat)
    (p : (n : Nat) → Block (Cell n))
    (e : ∀ n, k ≤ n → ∀ x b t, Executes (p n) b t ((f x).start n) (u x) ((g x).start n)) :
    Works B f g := by
  obtain ⟨q,hq⟩ := h
  exact ⟨k,fun n hn => ⟨p n,q,fun x => ⟨_,hq x,e n hn x⟩⟩⟩

theorem Works.pull (a : Works B f g) (w : Y → X) :
    Works (fun y => B (w y)) (fun y => f (w y)) (fun y => g (w y)) := by
  obtain ⟨k,hk⟩ := a
  refine ⟨k,fun n hn => ?_⟩
  obtain ⟨p,q,r⟩ := hk n hn
  exact ⟨p,q,fun y => r (w y)⟩

theorem Works.refl (B : X → Nat) (f : X → Bank) : Works B f f :=
  Works.of_steps (PBound.kon B 1) 0 (fun _ => walk .stay)
    (fun _ _ _ _ _ => executes_walk .stay)

theorem Works.congr (a : Works B f g) (e : ∀ x, g x = h x) : Works B f h :=
  (funext e : g = h) ▸ a

theorem Works.seq (a : Works B f g) (d : Works B g h) : Works B f h := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨j,hj⟩ := d
  refine ⟨k+j,fun n hn => ?_⟩
  obtain ⟨p,q,r⟩ := hk n (by omega)
  obtain ⟨z,u,c⟩ := hj n (by omega)
  refine ⟨p.seq z,q.add u,fun x => ?_⟩
  obtain ⟨i,hi,e⟩ := r x
  obtain ⟨l,hl,v⟩ := c x
  exact ⟨_,Nat.add_le_add hi hl,fun b t => (e b t).seq (v b (t+i))⟩

theorem Works.clear (h : PBound B (fun x => (f x).reg k)) :
    Works B f (fun x => (f x).set k 0) :=
  Works.of_steps (((PBound.kon _ 4).mul h).add (PBound.kon _ 2)) (k+1)
    (fun _ => fill (present k) k false) (fun _ hn _ _ _ => TapeMachine.clear hn)

theorem Works.copy (h : PBound B (fun x => (f x).reg j)) (e : ∀ x, (f x).reg k = 0) :
    Works B f (fun x => (f x).set k ((f x).reg j)) :=
  Works.of_steps (((PBound.kon _ 4).mul h).add (PBound.kon _ 2)) (j+1)
    (fun _ => fill (present j) k true) (fun _ hn x _ _ => TapeMachine.copy hn (e x))

theorem Works.length (h : PBound B (fun x => (f x).input.size)) (e : ∀ x, (f x).reg k = 0) :
    Works B f (fun x => (f x).set k (f x).input.size) :=
  Works.of_steps (((PBound.kon _ 4).mul h).add (PBound.kon _ 2)) 0
    (fun _ => fill occupied k true) (fun _ _ x _ _ => TapeMachine.length (e x))

theorem Works.inc (h : PBound B (fun x => (f x).reg k)) :
    Works B f (fun x => (f x).set k ((f x).reg k+1)) :=
  Works.of_steps (((PBound.kon _ 4).mul h).add (PBound.kon _ 3)) (k+1)
    (fun n => TapeMachine.inc n k) (fun _ hn _ _ _ => increment hn)

theorem Works.dec (h : PBound B (fun x => (f x).reg k)) :
    Works B f (fun x => (f x).set k ((f x).reg k-1)) := by
  have bound : PBound B (fun x =>
      2*(f x).reg k+1+1+1+(2*((f x).reg k-1)+1)) :=
    (((PBound.kon _ 4).mul h).add (PBound.kon _ 4)).mono (fun x => by omega)
  exact Works.of_steps bound (k+1) (fun n => TapeMachine.dec n k)
    (fun _ hn _ _ _ => decrement hn)

end ThreeRows.Bounded.Tableau.TapeMachine
