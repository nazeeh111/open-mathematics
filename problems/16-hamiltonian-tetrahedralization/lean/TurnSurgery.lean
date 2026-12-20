import Lean

set_option maxHeartbeats 4000000

/-!
Local gluing calculations for two turns. The material about the
six sides is invariant under cyclic relabeling. A chord marked i
cuts off sides i and i+1. A selected link i on the ring is replaced
by a path between those two sides.
-/
namespace TurnSurgery

inductive Port where
  | forward
  | backward
  | across
  deriving DecidableEq

/-- Each side of a separating triangle may rule out one of the
three links to omit. The labels on the two sides are already
identified by the original cut. -/
theorem common_turn (a b : Port) : ∃ t : Port, t ≠ a ∧ t ≠ b := by
  cases a <;> cases b <;>
    first | exact ⟨.forward, by decide⟩
          | exact ⟨.backward, by decide⟩
          | exact ⟨.across, by decide⟩

/-- Shrinking an odd arc to one node preserves the alternating
classes of the surviving rim links. -/
theorem shrink (i n j : Nat) :
    (i + (2*n+1) + j) % 2 = (i + 1 + j) % 2 := by omega

/-- Counts of residual sides at the two colors. There are c chords,
of which d cut off two contacts. The remainder have one contact each.
The residual contact numbers below are for the indicated central disk. -/
theorem remainder (c d a b : Nat) (lower : 1 ≤ c) (upper : c ≤ 3)
    (contained : d ≤ c) (forced : d ≤ 1)
    (positive : a + c + d = 4) (negative : b + d = c)
    (room : a + 2*c ≤ 6) :
    (c = 1 ∧ ((a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 0))) ∨
    (c = 2 ∧ ((a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 1))) ∨
    (c = 3 ∧ a = 0 ∧ b = 2) := by omega

/-- One doubled cut, normalized to the pair of sides 4,5. List the
allowed positions of the two other contacts. In the first four
positions the omitted pair cannot be consecutive. -/
theorem remaining_pair (i j : Nat) (less : i < j) (bound : j < 4)
    (avoid : ∀ k : Nat, k < 3 → k = i ∨ k = j ∨ k+1 = i ∨ k+1 = j) :
    (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 2) := by
  have p := avoid 0 (by decide)
  have q := avoid 1 (by decide)
  have r := avoid 2 (by decide)
  omega

/-- Boolean incidence data for six rim sides. -/
structure Rim where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

def legal (x : Rim) : Prop :=
  ¬ (x.a ∧ x.b) ∧ ¬ (x.b ∧ x.c) ∧ ¬ (x.c ∧ x.d) ∧
  ¬ (x.d ∧ x.e) ∧ ¬ (x.e ∧ x.f) ∧ ¬ (x.f ∧ x.a)

def active (p : Rim) : Rim :=
  ⟨p.f || p.a, p.a || p.b, p.b || p.c, p.c || p.d, p.d || p.e, p.e || p.f⟩

def doubles (c s : Rim) : Rim :=
  ⟨c.a && s.a && s.b, c.b && s.b && s.c, c.c && s.c && s.d,
   c.d && s.d && s.e, c.e && s.e && s.f, c.f && s.f && s.a⟩

def covered (c s : Rim) : Prop :=
  (c.a → s.a ∨ s.b) ∧ (c.b → s.b ∨ s.c) ∧ (c.c → s.c ∨ s.d) ∧
  (c.d → s.d ∨ s.e) ∧ (c.e → s.e ∨ s.f) ∧ (c.f → s.f ∨ s.a)

def contained (u p : Rim) : Prop :=
  (u.a → p.a) ∧ (u.b → p.b) ∧ (u.c → p.c) ∧
  (u.d → p.d) ∧ (u.e → p.e) ∧ (u.f → p.f)

def size (p : Rim) : Nat :=
  p.a.toNat + p.b.toNat + p.c.toNat + p.d.toNat + p.e.toNat + p.f.toNat

def choice (x : Rim) : Rim :=
  if x.a && x.d then ⟨true,false,false,false,true,false⟩
  else ⟨true,false,false,true,false,false⟩

/-- In any numbering the same selection realizes the missing ring link
on sides 0,1 and the missing spoke on side 2. In the exceptional branch,
the route on 4,5 joins a single active cut to one residual rim side. -/
theorem all_turns (x : Rim) (h : legal x) :
    let p := choice x
    let s := active p
    let d := doubles x s
    p.a = true ∧ s.c = false ∧ legal p ∧ size p = 2 ∧ size s = 4 ∧
    covered x s ∧ contained d p ∧ size d ≤ 1 ∧
    ((x.a ∧ x.d) → size x = 2 ∧ size d = 1) := by
  rcases x with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [legal, choice, active, doubles, covered, contained, size] at h ⊢

/-- The two ways to leave two pairs on a three-by-three split. -/
def crossPairs (a b c d : Nat) : List (Nat × Nat) := [(a,d),(b,c)]

def shift (n : Nat) (e : Nat × Nat) := ((e.1+n)%6,(e.2+n)%6)
def reflect (e : Nat × Nat) := ((8-e.1)%6,(8-e.2)%6)

theorem prescriptions :
    crossPairs 1 3 4 0 = [(1,0),(3,4)] ∧
    (crossPairs 2 3 5 0).map (shift 1) = [(3,1),(4,0)] ∧
    crossPairs 1 3 4 5 = [(1,5),(3,4)] ∧
    (crossPairs 1 3 4 5).map reflect = [(1,3),(5,4)] := by decide

#print axioms common_turn
#print axioms shrink
#print axioms remainder
#print axioms remaining_pair
#print axioms all_turns
#print axioms prescriptions
end TurnSurgery
