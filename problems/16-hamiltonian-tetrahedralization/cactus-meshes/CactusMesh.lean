import Std

/-!
Bookkeeping for the cactus construction. A state counts the cells used
and the number of vertices above its four-site reference. The geometry
establishes a derivation in this relation. No geometric predicate occurs
in the counting argument. A bare sector receives one cell for no extra
site. A cycle or a filled region uses the same allowance of one.
-/
namespace CactusMesh

inductive Kind where
  | sector
  | chain
  | whole
  | cycle
  | filled

def allowance : Kind → Nat
  | .chain | .whole => 0
  | _ => 1

/-- Local recurrences, indexed by state, vertex excess, and cell count. -/
inductive Build : Kind → Nat → Nat → Prop where
  | bare : Build .sector 0 1
  | substitute {d i} : Build .whole d i → Build .sector d i
  | pair {d e i j} : Build .sector d i → Build .sector e j →
      Build .chain (1+d+e) (i+j)
  | append {d e i j} : Build .chain d i → Build .sector e j →
      Build .chain (1+d+e) (i+j)
  | cone (d) : Build .whole d (2*d)
  | returned (d) {e j} : Build .chain e j → Build .whole (d+e) (2*d+j)
  | corner {d i} : Build .whole d i →
      (flat : Bool) → Build .whole (d+1) (i+(if flat then 1 else 2))
  | triangle {d e f i j k} :
      Build .sector d i → Build .sector e j → Build .sector f k →
      Build .cycle (1+d+e+f) (i+j+k)
  | around {d e i j} : Build .cycle d i → Build .sector e j →
      Build .cycle (1+d+e) (i+j)
  | start : Build .filled 0 1
  | startCycle {d i} : Build .cycle d i → Build .filled d i
  | single {d i} : Build .filled d i →
      (flat : Bool) → Build .filled (d+1) (i+(if flat then 1 else 2))
  | junction {d e i j} : Build .filled d i → Build .cycle e j →
      (flat : Bool) → Build .filled (d+e+1) (i+j+(if flat then 0 else 1))
  | exterior {d i} : Build .filled d i → (e : Nat) →
      Build .filled (d+e+1) (i+2*e+2)

theorem bound {mode d i} (h : Build mode d i) :
    i ≤ 2*d + allowance mode := by
  induction h <;> simp only [allowance] at * <;> try omega
  all_goals split <;> omega

theorem wholeBound {n i} (h : Build .whole (n-4) i) :
    i ≤ 2*n - 8 := by
  have j := bound h
  simp only [allowance] at j
  omega

theorem globalBound {n i} (n4 : n ≥ 4) (h : Build .filled (n-4) i) :
    i ≤ 2*n - 7 := by
  have j := bound h
  simp only [allowance] at j
  omega

/-- A ring with h replaced sectors gains the sum of their excesses
and loses at least one cell of its upper estimate per replacement. -/
inductive Row : Nat → Nat → Nat → Nat → Prop where
  | empty : Row 0 0 0 0
  | original {m h d i} : Row m h d i → Row (m+1) h d (i+1)
  | replaced {m h d i e j} : Row m h d i → Build .whole e j →
      Row (m+1) (h+1) (d+e) (i+j)

theorem rowBound {m h d i} (w : Row m h d i) : i+h ≤ m+2*d := by
  induction w with
  | empty => decide
  | original => omega
  | replaced _ u _ =>
    have j := bound u
    simp only [allowance] at j
    omega

theorem ringBound {m h d i} (w : Row m h d i) :
    i + m + h + 4 ≤ 2*(m+2+d) := by
  have z := rowBound w
  omega

end CactusMesh

#print axioms CactusMesh.bound
#print axioms CactusMesh.wholeBound
#print axioms CactusMesh.globalBound
#print axioms CactusMesh.rowBound
#print axioms CactusMesh.ringBound
