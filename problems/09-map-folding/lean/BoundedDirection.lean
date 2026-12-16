import BoundedPlacement
import HingeCoords

/-! The local edge tables are fixed finite lists. At a physical
turn the order of the two passes depends only on the row, parity
and the sign of a path edge. -/
namespace ThreeRows.Bounded
open Source Encoding Transmission Columns Lift

variable {X : Type} {ρ : X → State} {u v p : X → Nat}

theorem Calc.contains (hu : Calc ρ u) (hv : Calc ρ v) (hp : Calc ρ p)
    (edges : List Arrow) :
    Test ρ (fun x => (⟨u x,v x,p x⟩ : Arrow) ∈ edges) := by
  induction edges with
  | nil => exact (Test.const _ False).congr (fun _ => by simp)
  | cons a es ih =>
    have eq := (hu.eq (Calc.k _ a.a)).and ((hv.eq (Calc.k _ a.b)).and
      (hp.eq (Calc.k _ a.page)))
    apply (eq.or ih).congr
    intro x
    cases a
    simp

theorem Calc.min (hu : Calc ρ u) (hv : Calc ρ v) :
    Calc ρ (fun x => Nat.min (u x) (v x)) := by
  apply (hu.lt hv).select hu hv
  · intro x e; exact Nat.min_eq_left (Nat.le_of_lt e)
  · intro x e; exact Nat.min_eq_right (Nat.le_of_not_gt e)

theorem Calc.pathSign (h : Calc ρ u) (m : Nat) (n : Nat) (hn : 0 < n) :
    Test ρ (fun x => sign m (u x % n) = true) :=
  ((h.mod (Calc.k _ n)).menu (n := n) (fun _ => Nat.mod_lt _ hn)).test
    (fun i _ => sign m i = true) (fun _ => Test.const _ _)

variable (d : Data X) {s i r : X → Nat}

theorem Data.forward (hi : Calc d.state i) :
    Test d.state (fun x => (d.p x).forward (i x) = true) := by
  have zc := (Calc.k _ 10).mul d.vars
  have k := (hi.sub zc).sub (Calc.k _ 1)
  have vs := hi.pathSign 2 10 (by decide)
  have cs := k.pathSign 3 14 (by decide)
  have a := (hi.add (Calc.k _ 1)).lt zc
  have b := (hi.mod (Calc.k _ 10)).eq (Calc.k _ 9)
  have c := (k.mod (Calc.k _ 14)).eq (Calc.k _ 13)
  have vl := (b.and a).or (b.not.and vs)
  have cl := c.not.and cs.not
  have atZ := hi.eq zc
  apply (hi.lt zc).cases vl (atZ.or cl)
  · intro x h
    change east (d.t x) (i x) = true ↔ _
    by_cases h' : i x % 10 = 9 <;> simp [east,z,h,h']
  · intro x h
    change east (d.t x) (i x) = true ↔ _
    by_cases h' : i x = 10*d.t x
    · simp [east,z,h']
    · by_cases e : (i x-10*d.t x-1)%14 = 13 <;> simp [east,z,h,h',e]

theorem Data.low (hi : Calc d.state i) (hr : Calc d.state r) :
    Calc d.state (fun x => lowPass (d.p x) (i x) (r x)) := by
  have next := hi.add (Calc.k _ 1)
  have right := (hi.mod (Calc.k _ 2)).eq (Calc.k _ 1)
  have left : Test d.state (fun x => (i x % 2 == 1) = true) :=
    right.congr (fun x => by simp)
  have side := (hr.mod (Calc.k _ 2)).eq left.toNat
  have mir : Test d.state (fun x => mirrorRow (i x % 2 == 1) (r x) = true) :=
    side.congr (fun x => by simp [mirrorRow])
  exact mir.ite ((d.forward hi).ite next hi) ((d.forward hi).ite hi next)

theorem Data.edges (hs : Calc d.state s) (hi : Calc d.state i) :
    Choice d.state (fun x => internal (d.p x) (s x) (i x)) := by
  let E (q : Shape) (b : Block) :=
    (Panel.mk [b] 0).edges.map fun e =>
      if q != Shape.up && e.page < 2 then { e with page := 1 - e.page } else e
  intro F h
  exact d.shape hs (fun q x => F (E q (actual (d.p x) (s x) (i x))) x)
    (fun q => d.actualBlock hs hi (fun b x => F (E q b) x) (fun _ => h _))

theorem Data.arrow {a b : X → Cell} (ha : Address d.state a) (hb : Address d.state b)
    (hp : Calc d.state p) :
    Test d.state (fun x => direction (d.p x) (a x) (b x) (p x) = true) := by
  have privateEdge := (d.edges ha.slot ha.pass).test
    (fun es x => (⟨(a x).a,(b x).a,p x⟩ : Arrow) ∈ es)
    (ha.offset.contains hb.offset hp)
  have ht := ha.offset.div (d.width ha.slot ha.pass)
  have first := d.low (ha.pass.min hb.pass) ht
  have aSide := ha.slot.eq hb.slot
  have inside := (aSide.and privateEdge).or (aSide.not.and (ha.slot.lt hb.slot))
  apply (ha.pass.eq hb.pass).cases inside (ha.pass.eq first)
  · intro x e
    by_cases u : (a x).s = (b x).s <;> simp [direction,e,u]
  · intro x e
    simp [direction,e,row]

end ThreeRows.Bounded
