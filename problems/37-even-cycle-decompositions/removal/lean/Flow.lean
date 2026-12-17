import Reconnect

/-! A unit-capacity flow is represented by its list of oriented edges.
The value is specified by the net flow across each Boolean cut. -/

namespace Removal.Flow
open Removal
variable {V W : Type}

def flux (x : Shore V) (e : Edge V) : Int :=
  (x e.1).toNat - (Int.ofNat (x e.2).toNat)

def net (x : Shore V) : List (Edge V) → Int
  | [] => 0
  | e :: es => flux x e + net x es

def Carries (P : List (Edge V)) (r s : V) (k : Nat) :=
  ∀ x, net x P = k * flux x (r,s)

def Supports (G : List (Edge V)) (r s : V) (k : Nat) :=
  ∀ x : Shore V, x r = true → x s = false → k ≤ cut x G

def Tight (G : List (Edge V)) (r s : V) (k : Nat) (e : Edge V) :=
  ∃ x : Shore V, x r = true ∧ x s = false ∧ cut x G = k ∧ cost x e = 1

theorem net_append (x : Shore V) (A B : List (Edge V)) :
    net x (A ++ B) = net x A + net x B := by
  induction A with
  | nil => simp [net]
  | cons a A ih => simp [net, ih, Int.add_assoc]

theorem cutBound (x : Shore V) (G : List (Edge V)) : net x G ≤ (cut x G : Int) := by
  induction G with
  | nil => simp [net,cut]
  | cons e G ih =>
    have c : flux x e ≤ (cost x e : Int) := by
      unfold flux cost
      cases x e.1 <;> cases x e.2 <;> decide
    rw [net,cut,Int.natCast_add]
    exact Int.add_le_add c ih

variable {r s : V} {P F : List (Edge V)} {k : Nat}

theorem capacity (h : Carries P r s k) (G : List (Edge V)) :
    Supports (P ++ G) r s k := by
  intro x a b
  have := cutBound x P
  rw [h] at this
  simp [flux,a,b] at this
  rw [cut_append]
  omega

/-- Removed arcs A and first paths U form a circulation.
    Within each unused component U and the second paths B have opposite net flow. -/
theorem restore {A R U B : List (Edge V)}
    (p : Carries (A ++ R) r s k)
    (cycle : ∀ x, net x (A ++ U) = 0)
    (pair : ∀ x, net x (U ++ B) = 0) :
    Carries (R ++ B) r s k := by
  intro x
  have h := p x
  have f := cycle x
  have g := pair x
  simp only [net_append] at h f g ⊢
  omega

/-- The whole unused remainder is allowed in the new cut bound. -/
theorem reroute {A R U B : List (Edge V)}
    (p : Carries (A ++ R) r s k)
    (cycle : ∀ x, net x (A ++ U) = 0)
    (pair : ∀ x, net x (U ++ B) = 0) (T : List (Edge V)) :
    Supports (R ++ B ++ T) r s k :=
  capacity (restore p cycle pair) T

inductive Reach (cls : V → W) (P : List (Edge V)) : W → W → Prop where
  | refl (c) : Reach cls P c c
  | step {e : Edge V} {c} : e ∈ P → Reach cls P (cls e.2) c → Reach cls P (cls e.1) c

private theorem cutEQ (x : Shore V) (A : List (Edge V))
    (forward : ∀ e ∈ A, x e.2 = true → x e.1 = true) :
    net x A = (cut x A : Int) := by
  induction A with
  | nil => simp [net,cut]
  | cons e A ih =>
    have h := forward e (by simp)
    have fo : flux x e = (cost x e : Int) := by
      unfold flux cost
      revert h
      cases x e.1 <;> cases x e.2 <;> decide
    rw [cut,net,Int.natCast_add,fo,ih]
    exact fun f m => forward f (by simp [m])

theorem hit (x : Shore V) (A : List (Edge V)) {e : Edge V}
    (m : e ∈ A) (t : cost x e = 1) : 0 < cut x A := by
  induction A with
  | nil => simp at m
  | cons f A ih =>
    rw [cut]
    rcases List.mem_cons.mp m with rfl|q
    · omega
    · have := ih q
      omega

theorem zeroCut (x : Shore V) (A : List (Edge V))
    (cl : ∀ e ∈ A, x e.1 = x e.2) : cut x A = 0 := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    rw [cut,ih]
    · simp [cost,cl e (by simp)]
    · exact fun f m => cl f (by simp [m])

/-- In the quotient, an oriented edge without a return route crosses
    a minimum cut. No finiteness assumption on the set of component labels. -/
theorem tightOrReturn (cls : V → W) (cl : ∀ e ∈ F, cls e.1 = cls e.2)
    (p : Carries P r s k) {e : Edge V} (m : e ∈ P) :
    Tight (P ++ F) r s k e ∨ Reach cls P (cls e.2) (cls e.1) := by
  classical
  by_cases t : Reach cls P (cls e.2) (cls e.1)
  · exact .inr t
  left
  let x : Shore V := fun v => decide (Reach cls P (cls v) (cls e.1))
  have forward : ∀ f ∈ P, x f.2 = true → x f.1 = true := by
    intro f mem b
    exact decide_eq_true (Reach.step mem (of_decide_eq_true b))
  have z : cut x F = 0 := by
    apply zeroCut
    intro f mem
    simp [x,cl f mem]
  have through : cost x e = 1 := by
    have a : x e.1 = true := decide_eq_true (.refl _)
    have b : x e.2 = false := decide_eq_false t
    simp [cost,a,b]
  have pos := hit x P m through
  have rel := cutEQ x P forward
  rw [p] at rel
  refine ⟨x,?_⟩
  rw [cut_append,z,Nat.add_zero]
  unfold flux at rel
  simp only at rel
  cases u : x r <;> cases v : x s <;> simp [u,v] at rel <;> simp [through] <;> omega

theorem allTight (cls : V → W) (cl : ∀ e ∈ F, cls e.1 = cls e.2)
    (p : Carries P r s k)
    (dag : ∀ e ∈ P, ¬ Reach cls P (cls e.2) (cls e.1)) :
    ∀ e ∈ P, Tight (P ++ F) r s k e :=
  fun e m => (tightOrReturn cls cl p m).resolve_right (dag e m)

end Removal.Flow
