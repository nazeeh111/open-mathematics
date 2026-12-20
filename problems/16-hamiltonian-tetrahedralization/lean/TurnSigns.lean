import HexDirection

/-!
Integer part of the determinant argument for two turns.
All cycle lists and numbers of black triangles are unbounded.
The interpretation of the data in a plane graph is a written proof.
-/
namespace TurnSigns
open HexDirection

/-- Elimination of local face counts on the left of an arrow curve. -/
theorem disk_count (B W i l p L K j : Int)
    (assigned : B = i + l + j)
    (euler : B + W = 2*i + p + L - 2)
    (imbalance : 3*(B-W) = 2*l - p + 2*K - L) :
    2*l - p = L + K - 3 - 3*j := by
  omega

/-- The innermost directed circuit cannot be wholly selected. -/
theorem interior_cycle (B W i l p : Int)
    (assigned : B = i + l)
    (euler : B + W = 2*i + p - 2)
    (selected : B-W = 2*l-p) : False := by
  omega

/-- Each nontriangular region contributes at most its excess length.
Here s counts the positive boundary signs and b is the black excess. -/
theorem excess (d b s : Int) (lo : 4 ≤ d) (hi : s ≤ d)
    (edgeSum : 3*b = 2*s - d) : b ≤ d-4 := by
  omega

theorem density (v e f b w gaps : Int)
    (euler : v - e + f = 2)
    (lengths : 2*e = 4*f - b - w + gaps)
    (regions : w - b ≤ gaps) : e - b ≤ 2*v - 4 := by
  omega

theorem subtraction (v full cost minor : Int)
    (bound : full ≤ 2*v - 4) (loss : full - cost = 2 + minor) :
    cost ≤ 2*(v-3) - minor := by
  omega

theorem shared_capacity (v full cost tip block : Int)
    (bound : full ≤ 2*v - 4) (both : block ≤ 1)
    (loss : full - cost = 1 + tip + 2*block) :
    cost ≤ 2*(v-2) - tip - 3*block := by
  omega

/-- Length and sign of a closing arc with no black rim edge. -/
def sameSum (d : Int) : Int :=
  if d = 0 then 0 else if 0 < d then d - 3 else d + 3

/-- The two possible pairings for each of the two sinks.
The first coordinate describes the start at a, the second at d. -/
def arc (L K j : Int) : Int := L + K - 3 - 3*j

def mixedSum (sinkV firstH : Bool) : Int :=
  match sinkV, firstH with
  | true,  true  => arc 2 1 0 + arc 2 0 0
  | true,  false => arc 6 2 1 + arc 5 1 1
  | false, true  => arc 2 1 0 + arc 1 0 0
  | false, false => arc 5 2 1 + arc 5 1 1

inductive Mode where
  | bothSpokes
  | oneSpoke
  | bothRim
  | mixed (sinkV : Bool)

/-- An orbit specifies its fixed path weights and its two lists of
weights on each reversible circuit. -/
structure Orbit where
  paths : Weights
  circuits : Choices
  offset : Int
  firstH : Bool

def possible (k : Mode) (o : Orbit) : Prop :=
  match k with
  | .bothSpokes => 0 ≤ o.offset ∧ o.offset ≤ 2
  | .oneSpoke => -2 ≤ o.offset ∧ o.offset ≤ 1
  | .bothRim => -1 ≤ o.offset ∧ o.offset ≤ 1
  | .mixed _ => o.offset = 0

def pathSum (k : Mode) (o : Orbit) : Int :=
  match k with
  | .mixed v => mixedSum v o.firstH
  | _ => sameSum o.offset

def exponent (k : Mode) (m : Int) (o : Orbit) : Int :=
  m + 3*o.circuits.length + 2*o.offset - pathSum k o

/-- The parity equation is obtained by counting the negative turns. -/
def consistent (k : Mode) (m : Int) (o : Orbit) : Prop :=
  possible k o ∧ (m + 3*o.circuits.length - pathSum k o) % 2 = 0

private theorem offset_cases (d : Int) (l : -2 ≤ d) (r : d ≤ 2) :
    (d = -2 ∧ sameSum d = 1) ∨ (d = 2 ∧ sameSum d = -1) ∨
    (sameSum d = 2*d + 4 ∨ sameSum d = 2*d ∨ sameSum d = 2*d - 4) := by
  have h : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h with t|t|t|t|t <;> rw [t] <;> decide

set_option maxHeartbeats 3000000 in
theorem same_residue (k : Mode) (m : Int) (x y : Orbit)
    (hx : consistent k m x) (hy : consistent k m y)
    (len : x.circuits.length = y.circuits.length) :
    exponent k m x % 4 = exponent k m y % 4 := by
  cases k with
  | mixed v =>
    cases v <;> cases ha : x.firstH <;> cases hb : y.firstH <;>
      simp only [consistent,possible,exponent,pathSum,ha,hb,mixedSum,arc] at hx hy ⊢ <;>
      omega
  | bothSpokes | oneSpoke | bothRim =>
    simp only [consistent,possible,exponent,pathSum] at hx hy ⊢
    have a := offset_cases x.offset (by omega) (by omega)
    have b := offset_cases y.offset (by omega) (by omega)
    omega

def direction (k : Mode) (m : Int) (o : Orbit) : Int :=
  if exponent k m o % 4 = 0 then 1 else -1

theorem agreement (k : Mode) (m : Int) (x y : Orbit)
    (hx : consistent k m x) (hy : consistent k m y)
    (len : x.circuits.length = y.circuits.length) :
    direction k m x = direction k m y := by
  unfold direction
  rw [same_residue k m x y hx hy len]

theorem reverse_sign (p q : Int) (change : p-q = 6 ∨ q-p = 6)
    (even : p % 2 = 0) :
    (if p % 4 = 0 then (1 : Int) else -1) =
    -(if q % 4 = 0 then (1 : Int) else -1) := by
  split <;> split <;> omega

def contribution (k : Mode) (m : Int) (n : Nat) (o : Orbit) : Int :=
  direction k m o * alt o.circuits o.paths n

def allowed (k : Mode) (m : Int) (g o : Orbit) : Prop :=
  consistent k m o ∧ oriented o.circuits ∧ g.circuits.length ≤ o.circuits.length

private theorem square (k : Mode) (m : Int) (g : Orbit) (z : Int) :
    direction k m g * (direction k m g * z) = z := by
  unfold direction
  split <;> simp

private theorem tail (k : Mode) (m : Int) (g : Orbit) (gs : List Orbit)
    (gok : consistent k m g) (h : ∀ o ∈ gs, allowed k m g o) :
    0 ≤ direction k m g * (gs.map (contribution k m g.circuits.length)).sum := by
  induction gs with
  | nil => simp
  | cons o gs ih =>
    have t := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨hok,ori,lo⟩ := h o (by simp)
    have a : 0 ≤ direction k m g * contribution k m g.circuits.length o := by
      by_cases e : g.circuits.length = o.circuits.length
      · rw [contribution, ← agreement k m g o gok hok e, square, e,
          (degrees o.circuits).2.1]
        exact Int.le_of_lt (lead_positive _ ori)
      · rw [contribution, (degrees o.circuits).1 g.circuits.length (by omega)]
        simp
    rw [List.map_cons,List.sum_cons,Int.mul_add]
    omega

/-- At minimum circuit count the signed coefficient does not vanish. -/
theorem noncancellation (k : Mode) (m : Int) (g : Orbit) (gs : List Orbit)
    (h : ∀ o ∈ g :: gs, allowed k m g o) :
    ((g :: gs).map (contribution k m g.circuits.length)).sum ≠ 0 := by
  obtain ⟨gok,ori,_⟩ := h g (by simp)
  have t := tail k m g gs gok (fun u hu => h u (List.mem_cons_of_mem _ hu))
  have a : 0 < direction k m g * contribution k m g.circuits.length g := by
    rw [contribution,square,(degrees g.circuits).2.1]
    exact lead_positive _ ori
  intro z
  have bad := congrArg (fun x => direction k m g * x) z
  dsimp only at bad
  rw [List.map_cons,List.sum_cons,Int.mul_add,Int.mul_zero] at bad
  omega

/-- The offset restriction matters. The two end offsets would have
opposite signs if allowed together. -/
theorem opposite_offsets :
    (2*2 - sameSum 2 + 1) % 4 = 2 ∧
    (2*(-2) - sameSum (-2) + 1) % 4 = 0 := by decide

#print axioms disk_count
#print axioms interior_cycle
#print axioms excess
#print axioms density
#print axioms subtraction
#print axioms shared_capacity
#print axioms same_residue
#print axioms reverse_sign
#print axioms noncancellation
#print axioms opposite_offsets

end TurnSigns
