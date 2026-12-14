import MachineBounds

/-! Expressions with a one-tape implementation. A location map L
specifies the registers representing the current stack of indices.
All scratch tracks except the result are restored to zero. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Bits

variable {X Y : Type} {B : X → Nat} {ρ : X → Bank} {L : Nat → Nat}
variable {k j : Nat} {u : X → Nat} {f g : State → Nat}

def Limited (B : X → Nat) (ρ : X → Bank) :=
  ∃ p : Poly, ∀ x, (ρ x).input.size ≤ p.atN (B x) ∧ ∀ i, (ρ x).reg i ≤ p.atN (B x)

def Fresh (ρ : X → Bank) (k : Nat) := ∀ x i, k ≤ i → (ρ x).reg i = 0

def Uses (L : Nat → Nat) (k : Nat) := ∀ i, L i < k

def Bank.view (m : Bank) (L : Nat → Nat) : State :=
  ⟨tape m.input m.cert,fun i => m.reg (L i)⟩

theorem Bank.view_set (m : Bank) (h : Uses L k) (v : Nat) :
    (m.set k v).view L = m.view L := by
  unfold view
  congr 1
  exact funext fun i => off_set (Nat.ne_of_lt (h i))

theorem Uses.next (h : Uses L k) : Uses L (k+1) :=
  fun i => Nat.lt_succ_of_lt (h i)

theorem Fresh.set (e : Fresh ρ k) (le : k ≤ j) (u : X → Nat) :
    Fresh (fun x => (ρ x).set j (u x)) (j+1) := by
  intro x i hi
  rw [Bank.off_set (show i ≠ j by omega)]
  exact e _ _ (by omega)

theorem Limited.pull (h : Limited B ρ) (x : Y → X) :
    Limited (fun a => B (x a)) (fun a => ρ (x a)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun a => hp (x a)⟩

theorem Limited.set (h : Limited B ρ) (k : Nat) (v : PBound B u) :
    Limited B (fun x => (ρ x).set k (u x)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := v
  refine ⟨p.add q,fun x => ⟨Nat.le_trans (hp x).1 (Nat.le_add_right _ _),fun i => ?_⟩⟩
  rw [Bank.reg_set]
  dsimp only [Poly.atN]
  split
  · exact Nat.le_trans (hq x) (Nat.le_add_left _ _)
  · exact Nat.le_trans ((hp x).2 i) (Nat.le_add_right _ _)

theorem Limited.length (h : Limited B ρ) : PBound B (fun x => (ρ x).input.size) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x => (hp x).1⟩

theorem Limited.reg (h : Limited B ρ) (i : Nat) : PBound B (fun x => (ρ x).reg i) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x => (hp x).2 i⟩

def Expressed (f : State → Nat) := ∃ c : Code, ∀ s, c.val s = f s

theorem Expressed.bound (r : Expressed f) (h : Limited B ρ) (L : Nat → Nat) :
    PBound B (fun x => f ((ρ x).view L)) := by
  obtain ⟨c,hc⟩ := r
  obtain ⟨p,hp⟩ := h
  refine ⟨c.bound.comp (p.add (.const 1)),fun x => ?_⟩
  simp only [Poly.subst,← hc]
  refine Nat.le_trans (c.le_cost _) (c.polynomial ?_)
  · constructor
    · intro z i j a
      have v := (small (ρ x).input (ρ x).cert).1 z i j a
      exact Nat.le_trans v (Nat.add_le_add_right (hp x).1 _)
    · intro i
      exact Nat.le_trans ((hp x).2 (L i)) (Nat.le_succ _)

structure Realizes (f : State → Nat) : Prop where
  expr : Expressed f
  compute : ∀ {X : Type} {B : X → Nat} {ρ : X → Bank} {k : Nat} {L : Nat → Nat},
    Limited B ρ → Fresh ρ k → Uses L k →
    Works B ρ (fun x => (ρ x).set k (f ((ρ x).view L)))

theorem Realizes.congr (r : Realizes f) (e : ∀ s, f s = g s) : Realizes g :=
  (funext e : f = g) ▸ r

theorem Realizes.kon (n : Nat) : Realizes (fun _ => n) := by
  refine ⟨⟨.lit n,fun _ => rfl⟩,?_⟩
  intro X B ρ k L _ e _
  induction n with
  | zero =>
    exact (Works.refl B ρ).congr fun x => (Bank.restore (e x k (Nat.le_refl _))).symm
  | succ n ih =>
    have a : PBound B (fun x => ((ρ x).set k n).reg k) := by
      simpa using PBound.kon B n
    exact (ih.seq (Works.inc a)).congr fun x => by simp

theorem Realizes.index (i : Nat) : Realizes (fun s => s.reg i) := by
  refine ⟨⟨.reg i,fun _ => rfl⟩,?_⟩
  intro X B ρ k L h e _
  exact Works.copy (h.reg (L i)) (fun x => e x k (Nat.le_refl _))

theorem Realizes.size : Realizes (fun s => s.tape 0 0 0 0) := by
  refine ⟨⟨.read 0 (.lit 0) (.lit 0) (.lit 0),fun _ => rfl⟩,?_⟩
  intro X B ρ k L h e _
  exact Works.length h.length (fun x => e x k (Nat.le_refl _))

end ThreeRows.Bounded.Tableau.TapeMachine
