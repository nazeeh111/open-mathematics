import Reconnect

namespace Removal
variable {V : Type}

def left (x y : Shore V) : Shore V := fun v => x v && y v
def inv (x : Shore V) : Shore V := fun v => !(x v)
def allV : Shore V := fun _ => true

def off (P Q : Shore V) : Prop := ∀ v, P v = true → Q v = false
def On (S : Shore V) (u v : V) : Prop := S u = true ∧ S v = true

/-- The portion of the boundary of W leading directly to old vertices.
    A bit vector x selects its ends in W. -/
def charged (W C x : Shore V) (e : Edge V) : Nat :=
  if (W e.1 && x e.1 && !W e.2 && !C e.2) ||
     (W e.2 && x e.2 && !W e.1 && !C e.1) then 1 else 0

def fees (W C x : Shore V) : List (Edge V) → Nat
  | [] => 0
  | e :: E => charged W C x e + fees W C x E

theorem flipCost (E : List (Edge V)) (x : Shore V) :
    cut (inv x) E = cut x E := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [cut, ih, cost, inv]

theorem chargeIneq (E : List (Edge V)) (W C x : Shore V) (away : off C x) :
    cut (left W x) E ≤ cut x E + fees W C x E := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons e E ih =>
    have a := away e.1
    have b := away e.2
    have t : cost (left W x) e ≤ cost x e + charged W C x e := by
      unfold cost charged left
      revert a b
      cases W e.1 <;> cases W e.2 <;> cases x e.1 <;> cases x e.2 <;>
        cases C e.1 <;> cases C e.2 <;> decide
    simp only [cut, fees]
    omega

theorem chargeBound (E : List (Edge V)) (W C x : Shore V) :
    fees W C x E ≤ fees W C allV E := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons e E ih =>
    have a : charged W C x e ≤ charged W C allV e := by
      unfold charged allV
      cases W e.1 <;> cases W e.2 <;> cases C e.1 <;> cases C e.2 <;>
        cases x e.1 <;> cases x e.2 <;> decide
    simp only [fees]
    omega

set_option maxHeartbeats 2000000 in
theorem disjointFees (E : List (Edge V)) (W C x y : Shore V)
    (disj : off (left W x) y) :
    fees W C x E + fees W C y E ≤ fees W C allV E := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons e E ih =>
    have h1 := disj e.1
    have h2 := disj e.2
    have a : charged W C x e + charged W C y e ≤ charged W C allV e := by
      unfold left at h1 h2
      unfold charged allV
      revert h1 h2
      cases W e.1 <;> cases W e.2 <;> cases x e.1 <;> cases x e.2 <;>
        cases y e.1 <;> cases y e.2 <;> cases C e.1 <;> cases C e.2 <;> decide
    simp only [fees]
    omega

/-- Hypotheses at the change of cycles. The original graph has edges
    R ++ P ++ D, the new residual R ++ P, with P the intact cycle.
    The cut lower bounds refer only to subsets of W.
    U contains W and subdivision vertices on P. -/
structure Move (R P D : List (Edge V)) (C W U : Shore V) : Prop where
  inside : ∀ v, U v = true → C v = false → W v = true
  far : ∀ x, cut x P = 0 → off C x ∨ off C (inv x)
  connected : ∀ x u v, On U u v → x u ≠ x v → 2 ≤ cut x R
  bound : fees W C allV (R ++ P) ≤ 2
  avoids : ∀ x, cut (left W x) D = 0
  regular : ∀ x u, left W x u = true → 4 ≤ cut (left W x) (R ++ P ++ D)
  atom : ∀ x u v, On (left W x) u v → u ≠ v → 6 ≤ cut (left W x) (R ++ P ++ D)

def Only (W x : Shore V) (u : V) : Prop :=
  left W x u = true ∧ ∀ v, left W x v = true → u = v

def Lost (E : List (Edge V)) (C W : Shore V) (u : V) : Prop :=
  ∃ x, Only W x u ∧ fees W C x E = 2

variable {R P D : List (Edge V)} {C W U : Shore V}

set_option maxHeartbeats 2000000 in
theorem uniqueLoss (h : Move R P D C W U) {u v : V}
    (lu : Lost (R ++ P) C W u) (lv : Lost (R ++ P) C W v) : u = v := by
  obtain ⟨x,hx,e⟩ := lu
  obtain ⟨y,hy,f⟩ := lv
  apply Classical.byContradiction
  intro ne
  have disj : off (left W x) y := by
    intro w hw
    cases t : y w with
    | false => rfl
    | true =>
      have a : W w = true := (Bool.and_eq_true _ _ |>.mp hw).1
      exact (ne ((hx.2 w hw).trans (hy.2 w (by simp [left, a, t])).symm)).elim
  have b := disjointFees (R ++ P) W C x y disj
  have := h.bound
  omega

theorem cutLoss (h : Move R P D C W U) (x : Shore V) (away : off C x)
    (small : cut x (R ++ P) ≤ 2) (u : V) (hu : U u = true) (xu : x u = true) :
    Lost (R ++ P) C W u := by
  have cu : C u = false := by
    cases e : C u with
    | false => rfl
    | true => exact (Bool.false_ne_true ((away u e).symm.trans xu)).elim
  have active : left W x u = true := by simp [left, h.inside u hu cu, xu]
  have l := h.regular x u active
  have k := chargeIneq (R ++ P) W C x away
  have t := chargeBound (R ++ P) W C x
  have r := h.bound
  rw [cut_append, h.avoids] at l
  refine ⟨x,⟨active,?_⟩,by omega⟩
  intro v hv
  apply Classical.byContradiction
  intro ne
  have big := h.atom x u v ⟨active,hv⟩ ne
  rw [cut_append,h.avoids] at big
  omega

/-- All vertices of U except at most one are inseparable by a cut
    of size zero, one or two in the new residual graph. -/
theorem transfer (h : Move R P D C W U) (x : Shore V) {u v : V}
    (region : On U u v) (differs : x u ≠ x v) (small : cut x (R ++ P) ≤ 2) :
    Lost (R ++ P) C W u ∨ Lost (R ++ P) C W v := by
  have inside := h.connected x u v region differs
  have zero : cut x P = 0 := by rw [cut_append] at small; omega
  have either (z : Shore V) (away : off C z) (s : cut z (R ++ P) ≤ 2)
      (ne : z u ≠ z v) : Lost (R ++ P) C W u ∨ Lost (R ++ P) C W v := by
    cases e : z u with
    | true => exact .inl (cutLoss h z away s u region.1 e)
    | false =>
      have j : z v = true := by
        cases t : z v with
        | true => rfl
        | false => exact (ne (e.trans t.symm)).elim
      exact .inr (cutLoss h z away s v region.2 j)
  rcases h.far x zero with o | o
  · exact either x o small differs
  · exact either (inv x) o (by rwa [flipCost]) (by simpa [inv] using differs)

end Removal
