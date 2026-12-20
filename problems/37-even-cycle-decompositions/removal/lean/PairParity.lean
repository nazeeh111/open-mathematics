import PairBase

/-! An invariant of every partial balanced cycle decomposition.
At equality the projections on the first pentagon have even cardinality. -/
namespace Removal.Pairs
open Quartic

set_option maxRecDepth 4000
set_option maxHeartbeats 2200000

def tight (x : Vector) := ∀ v : V, inner x v.2 = outer x v

def par (x : Vector) := x (0,0) ^^ x (0,1) ^^ x (0,2) ^^ x (0,3) ^^ x (0,4)

def Good (x : Vector) :=
  (∀ v : V, inner x v.2 ≤ outer x v) ∧ (tight x → par x = false)

private theorem pentagon : ∀ a b c d e f g k l m : Bool,
    (two e a = two l f ∧ two e a ≤ 1) →
    (two a b = two m g ∧ two a b ≤ 1) →
    (two b c = two f k ∧ two b c ≤ 1) →
    (two c d = two g l ∧ two c d ≤ 1) →
    (two d e = two k m ∧ two d e ≤ 1) →
    (a ^^ b ^^ c ^^ d ^^ e) = false := by decide

private theorem singleGood {x : Vector} (cyc : G.Cycle x) (bal : h x = false) :
    Good x := by
  have bd := noDouble cyc bal
  constructor
  · intro v
    have d := cyc.simple v
    rw [degree] at d
    have := bd v.2
    omega
  · intro t
    have eq (i : Fin 5) : outer x (false,i) = outer x (true,i) ∧
        outer x (false,i) ≤ 1 := by
      rw [← t, ← t]
      exact ⟨rfl, bd i⟩
    exact pentagon (x (0,0)) (x (0,1)) (x (0,2)) (x (0,3)) (x (0,4))
      (x (1,0)) (x (1,1)) (x (1,2)) (x (1,3)) (x (1,4))
      (eq 0) (eq 1) (eq 2) (eq 3) (eq 4)

private theorem addTwo {x y : Vector} (a : apart x y) (i j : E) :
    two (plus x y i) (plus x y j) = two (x i) (x j) + two (y i) (y j) :=
  let t : ∀ u v w z : Bool, (u = true → w = false) → (v = true → z = false) →
      two (u ^^ w) (v ^^ z) = two u v + two w z := by decide
  t _ _ _ _ (a i) (a j)

private theorem addPar (x y : Vector) : par (plus x y) = (par x ^^ par y) := by
  have step : ∀ u v w z : Bool, ((u ^^ v) ^^ (w ^^ z)) = ((u ^^ w) ^^ (v ^^ z)) := by decide
  unfold par plus
  rw [step (x (0,0)) (y (0,0)), step _ _ (x (0,2)) (y (0,2)),
      step _ _ (x (0,3)) (y (0,3)), step _ _ (x (0,4)) (y (0,4))]

private theorem joinGood {x y : Vector} (a : apart x y) (gx : Good x) (gy : Good y) :
    Good (plus x y) := by
  have addI (i : Fin 5) : inner (plus x y) i = inner x i + inner y i :=
    addTwo a (2,i) (3,i)
  have addO (v : V) : outer (plus x y) v = outer x v + outer y v :=
    addTwo a (slot v 0) (slot v 1)
  constructor
  · intro v
    rw [addI,addO]
    exact Nat.add_le_add (gx.1 v) (gy.1 v)
  · intro t
    have parts (v : V) : inner x v.2 = outer x v ∧ inner y v.2 = outer y v := by
      have p := t v
      rw [addI,addO] at p
      have := gx.1 v
      have := gy.1 v
      omega
    rw [addPar, gx.2 (fun v => (parts v).1), gy.2 (fun v => (parts v).2)]
    rfl

theorem invariant {x : Vector} (p : G.CyclePartition h x) : Good x := by
  induction p with
  | empty => exact ⟨fun _ => Nat.le_refl _,fun _ => rfl⟩
  | single c b => exact singleGood c b
  | join a _ _ f g => exact joinGood a f g

theorem noPartition : ¬ G.CyclePartition h total := by
  intro p
  have f : par total = false := (invariant p).2 (fun _ => rfl)
  exact Bool.noConfusion f

end Removal.Pairs
