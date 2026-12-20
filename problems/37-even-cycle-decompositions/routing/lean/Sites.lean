import Std

/- Binary coordinate identities for symplectic deletion and path pairing. -/
namespace Routing.Sites

abbrev Pair := Bool × Bool

local instance pairQuantifier (p : Pair → Prop) [∀ x, Decidable (p x)] :
    Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b : Bool, p (a,b)) ⟨fun h x => h x.1 x.2, fun h a b => h (a,b)⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def add (x y : Pair) : Pair := (x.1 ^^ y.1, x.2 ^^ y.2)
def bracket (x y : Pair) : Bool := (x.1 && y.2) ^^ (x.2 && y.1)
def z : Pair := (false,false)

theorem addCancel (x y : Pair) : add x y = z ↔ x = y := by
  revert x y; decide

theorem addLeft (x y a : Pair) : bracket (add x y) a = (bracket x a ^^ bracket y a) := by
  revert x y a; decide

theorem parallel (p x : Pair) (ne : p ≠ z) :
    bracket p x = false ↔ x = z ∨ x = p := by
  revert p x; decide

theorem annihilate (p x y : Pair) (ne : p ≠ z)
    (a : bracket p x = false) (b : bracket p y = false) :
    bracket x y = false := by
  revert p x y; decide

theorem sameForm (p x y : Pair) (h : bracket p x = bracket p y) :
    bracket p (add x y) = false := by
  revert p x y; decide

theorem otherSum (d p q x : Pair) (nd : d ≠ z) (np : p ≠ z) (nq : q ≠ z)
    (dp : d ≠ p) (dq : d ≠ q) (pq : p ≠ q) :
    (bracket p x ^^ bracket q x) = bracket d x := by
  revert d p q x; decide

theorem equalFactors (d p q x : Pair) (nd : d ≠ z) (np : p ≠ z) (nq : q ≠ z)
    (dp : d ≠ p) (dq : d ≠ q) (h : bracket d x = false) :
    bracket p x = bracket q x ∧ (x ≠ z → bracket p x = true) := by
  revert d p q x; decide

variable {V : Type}

def total (x y : V → Pair) : List V → Bool
  | [] => false
  | v :: R => bracket (x v) (y v) ^^ total x y R

theorem vanish {x y : V → Pair} {R : List V}
    (off : ∀ u ∈ R, x u = z) : total x y R = false := by
  induction R with
  | nil => rfl
  | cons u R ih =>
    have h := ih (fun j hj => off j (List.mem_cons_of_mem u hj))
    rw [total, off u (by simp), h]
    rfl

/-- Orthogonality implies uniqueness of lifting through one deleted site.
The direction x+y is orthogonal to a witness for the nonzero restriction. -/
theorem project {x y w : V → Pair} {v : V} {R : List V} {p : Pair}
    (ne : p ≠ z) (hit : bracket p (w v) = true)
    (perp : total (fun i => add (x i) (y i)) w (v :: R) = false)
    (slice : bracket p (x v) = bracket p (y v))
    (agree : ∀ i ∈ R, x i = y i) : x v = y v := by
  have h : total (fun i => add (x i) (y i)) w R = false :=
    vanish (fun u hu => (addCancel _ _).mpr (agree u hu))
  rw [total,h] at perp
  cases (parallel _ _ ne).mp (sameForm _ _ _ slice) with
  | inl zero => exact (addCancel _ _).mp zero
  | inr eq =>
    change (bracket (add (x v) (y v)) (w v) ^^ false) = false at perp
    rw [eq,hit] at perp
    contradiction

theorem remainingIsotropic {x y : V → Pair} {v : V} {R : List V} {p : Pair}
    (ne : p ≠ z) (iso : total x y (v :: R) = false)
    (h : bracket p (x v) = false) (k : bracket p (y v) = false) :
    total x y R = false := by
  simpa [total, annihilate p (x v) (y v) ne h k] using iso

/-- The comparison bits on four even slots form a symplectic pair. -/
def rho (a b c : Bool) : Pair := (a ^^ b, a ^^ c)

theorem localDot (a b c d e f : Bool) :
    bracket (rho a b c) (rho d e f) =
      ((a && d) ^^ (b && e) ^^ (c && f) ^^ ((a ^^ b ^^ c) && (d ^^ e ^^ f))) := by
  revert a b c d e f; decide

theorem localZero (a b c : Bool) :
    rho a b c = z ↔ a = b ∧ a = c ∧ a = (a ^^ b ^^ c) := by
  revert a b c; decide

/-- A cycle restricted to one layer makes zero contribution. The layer may
contain all four slots, in which case only the coefficient must vanish. -/
theorem layer (a b c u v w : Bool)
    (p : u = true → a = true) (q : v = true → b = true)
    (r : w = true → c = true)
    (t : (u ^^ v ^^ w) = true → (a ^^ b ^^ c) = true) :
    bracket (rho a b c) (rho u v w) = false := by
  revert a b c u v w; decide

/-- Fixing one form per site leaves the other form onto. -/
theorem prescribe (L : (V → Pair) → Prop) (I : List V)
    (onto : ∀ f : V → Pair, ∃ x, L x ∧ ∀ v ∈ I, x v = f v)
    (a d p : V → Pair) (b : V → Bool)
    (ok : ∀ v ∈ I, d v ≠ z ∧ p v ≠ z ∧ d v ≠ p v) :
    ∃ x, L x ∧ ∀ v ∈ I, bracket (d v) (x v) = bracket (d v) (a v) ∧
        bracket (p v) (x v) = b v := by
  let f := fun v => if bracket (p v) (a v) = b v then a v else add (a v) (d v)
  obtain ⟨x,hx,eq⟩ := onto f
  refine ⟨x,hx,?_⟩
  intro v hv
  rw [eq v hv]
  have aux : ∀ i j k : Pair, ∀ c : Bool, j ≠ z ∧ k ≠ z ∧ j ≠ k →
      let y := if bracket k i = c then i else add i j
      bracket j y = bracket j i ∧ bracket k y = c := by decide
  exact aux _ _ _ _ (ok v hv)

end Routing.Sites
