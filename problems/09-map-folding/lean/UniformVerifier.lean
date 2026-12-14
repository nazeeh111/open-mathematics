import NumericWitness
import BoundedDirection

/-!
A uniform bounded program checks the supplied rank array against the
label word. The input interface clips any out-of-range values. The
meaning of acceptance is unchanged on arbitrary arrays.
-/
namespace ThreeRows.Bounded
open Scan

def witnessTape (w z : Buf) : Tape
  | 0, _, _, _ => w.size
  | 1, _, _, _ => min z.size (limit w+1)
  | 2, i, _, _ => min (get w i) 2
  | 3, i, _, _ => value w z i
  | _+4, _, _, _ => 0

theorem witness_bound (w z : Buf) :
    Small (initial (witnessTape w z)) (2*w.size+3) := by
  have hl : limit w+1 ≤ 2*w.size+3 := by unfold limit cols; omega
  constructor
  · intro f x y k
    change witnessTape w z f x y k ≤ _
    match f with
    | 0 => rw [witnessTape]; omega
    | 1 => rw [witnessTape]; omega
    | 2 => rw [witnessTape]; omega
    | 3 => rw [witnessTape,value]; omega
    | _+4 => exact Nat.zero_le _
  · exact fun _ => Nat.zero_le _

structure Request (X : Type) where
  word : X → Buf
  ranks : X → Buf
  reg : X → Nat → Nat

variable {X : Type} {ρ : X → State} {i : X → Nat}

theorem Calc.all {f : X → Nat → Prop} (a : Calc ρ i)
    (h : Test (under ρ) (fun p => f p.1 p.2)) :
    Test ρ (fun x => ∀ j, j < i x → f x j) :=
  (a.any (f := fun x j => ¬f x j) h.not).not.congr (fun _ => by simp)

theorem Test.implies {p q : X → Prop} (a : Test ρ p) (b : Test ρ q) :
    Test ρ (fun x => p x → q x) :=
  (a.not.or b).congr (fun x => by by_cases e : p x <;> simp [e])

structure Edge (ρ : X → State) (e : X → Arrow) : Prop where
  a : Calc ρ (fun x => (e x).a)
  b : Calc ρ (fun x => (e x).b)
  p : Calc ρ (fun x => (e x).page)

theorem Edge.up {e : X → Arrow} (h : Edge ρ e) : Edge (under ρ) (fun p => e p.1) :=
  ⟨h.a.up,h.b.up,h.p.up⟩

theorem Edge.place {a b s p : X → Nat} {m : X → Bool}
    (ha : Calc ρ a) (hb : Calc ρ b) (hs : Calc ρ s) (hp : Calc ρ p)
    (hm : Test ρ (fun x => m x = true)) :
    Edge ρ (fun x => Scan.place (a x) (b x) (s x) (p x) (m x)) := by
  have same := (((hs.mod (Calc.k _ 2)).eq (Calc.k _ 0)).iff hm).congr
    (q := fun x => ((s x % 2 == 0) == m x) = true)
    (fun x => by cases e : m x <;> simp [e])
  refine ⟨(same.ite ha hb).congr ?_,(same.ite hb ha).congr ?_,hp.congr ?_⟩
  all_goals
    intro x
    unfold Scan.place
    split <;> rfl

namespace Request
variable (d : Request X) {r c : X → Nat}

def state (x : X) : State := ⟨witnessTape (d.word x) (d.ranks x),d.reg x⟩
def more : Request (X × Nat) :=
  ⟨fun p => d.word p.1,fun p => d.ranks p.1,fun p => ((d.state p.1).push p.2).reg⟩

theorem size : Calc d.state (fun x => (d.word x).size) :=
  Calc.read 0 (Calc.k _ 0) (Calc.k _ 0) (Calc.k _ 0)
theorem width : Calc d.state (fun x => cols (d.word x)) :=
  (d.size.add (Calc.k _ 3)).div (Calc.k _ 5)
theorem cells : Calc d.state (fun x => limit (d.word x)) :=
  (Calc.k _ 3).mul d.width

theorem digit (h : Calc d.state i) :
    Calc d.state (fun x => min (get (d.word x) (i x)) 2) :=
  Calc.read 2 h (Calc.k _ 0) (Calc.k _ 0)

theorem mountain (h : Calc d.state i) :
    Test d.state (fun x => bit (d.word x) (i x) = true) :=
  ((d.digit h).eq (Calc.k _ 0)).congr (fun _ => by simp [bit])

theorem rank (h : Calc d.state i) :
    Calc d.state (fun x => value (d.word x) (d.ranks x) (i x)) :=
  Calc.read 3 h (Calc.k _ 0) (Calc.k _ 0)

theorem downEdge (hr : Calc d.state r) (hc : Calc d.state c) :
    Edge d.state (fun x => down (cols (d.word x)) (d.word x) (r x) (c x)) := by
  have pair := (hr.mul (((Calc.k _ 2).mul d.width).sub (Calc.k _ 1))).add
    ((Calc.k _ 2).mul hc)
  have addr := pair.add (((hc.add (Calc.k _ 1)).lt d.width).ite (Calc.k _ 1) (Calc.k _ 0))
  have par : Test d.state (fun x => (r x % 2 == 0) = true) :=
    ((hr.mod (Calc.k _ 2)).eq (Calc.k _ 0)).congr (fun _ => by simp)
  exact Edge.place ((hr.mul d.width).add hc) (((hr.add (Calc.k _ 1)).mul d.width).add hc)
    (hr.add hc) (par.ite (Calc.k _ 2) (Calc.k _ 3)) (d.mountain addr)

theorem rightEdge (hr : Calc d.state r) (hc : Calc d.state c) :
    Edge d.state (fun x => right (cols (d.word x)) (d.word x) (r x) (c x)) := by
  have row := hr.mul (((Calc.k _ 2).mul d.width).sub (Calc.k _ 1))
  have addr := row.add ((hr.lt (Calc.k _ 2)).ite ((Calc.k _ 2).mul hc) hc)
  have par : Test d.state (fun x => (c x % 2 == 0) = true) :=
    ((hc.mod (Calc.k _ 2)).eq (Calc.k _ 0)).congr (fun _ => by simp)
  exact Edge.place ((hr.mul d.width).add hc) ((hr.mul d.width).add (hc.add (Calc.k _ 1)))
    (hr.add hc) (par.ite (Calc.k _ 0) (Calc.k _ 1)) (d.mountain addr)

theorem each {P : X → Arrow → Prop}
    (h : ∀ e, Edge d.more.more.state e →
      Test d.more.more.state (fun p => P p.1.1 (e p))) :
    Test d.state (fun x => Every (d.word x) (P x)) := by
  have u := (Calc.index d.state).up
  have v := Calc.index d.more.state
  unfold Every
  refine Test.and ((Calc.k _ 2).all ?_) ((Calc.k _ 3).all ?_)
  · refine d.width.up.all ?_
    exact h _ (d.more.more.downEdge u v)
  · refine (d.width.up.sub (Calc.k _ 1)).all ?_
    exact h _ (d.more.more.rightEdge u v)

theorem proper : Test d.state (fun x => Proper (d.word x) (d.ranks x)) := by
  have count := d.size.eq (((Calc.k _ 5).mul d.width).sub (Calc.k _ 3))
  have sizeRank : Calc d.state
      (fun x => min (d.ranks x).size (limit (d.word x)+1)) :=
    Calc.read 1 (Calc.k _ 0) (Calc.k _ 0) (Calc.k _ 0)
  unfold Proper
  refine count.and (Test.and (d.size.all ?_) ((sizeRank.eq d.cells).and (d.cells.all ?_)))
  · exact (d.more.digit (Calc.index d.state)).lt (Calc.k _ 2)
  · exact (d.more.rank (Calc.index d.state)).lt d.cells.up

theorem orders : Test d.state (fun x => Orders (d.word x) (d.ranks x)) := by
  dsimp only [Orders]
  refine Test.and (d.cells.all ?_) (Test.and (d.each ?_) (d.each ?_))
  · refine d.cells.up.all ?_
    have a := (Calc.index d.state).up
    have b := Calc.index d.more.state
    exact ((d.more.more.rank a).eq (d.more.more.rank b)).implies (a.eq b)
  · intro e h
    exact (d.more.more.rank h.a).lt (d.more.more.rank h.b)
  · intro e h
    refine d.more.more.each ?_
    intro f u
    have a := d.more.more.more.more.rank h.up.up.a
    have b := d.more.more.more.more.rank h.up.up.b
    have c := d.more.more.more.more.rank u.a
    have t := d.more.more.more.more.rank u.b
    exact (h.up.up.p.eq u.p).implies ((a.lt c).and ((c.lt b).and (b.lt t))).not

theorem correct : Test d.state (fun x => Witness.verify (d.word x) (d.ranks x) = true) :=
  (((Calc.k _ 0).lt d.width).and (d.proper.and d.orders)).congr
    (fun _ => Scan.verify _ _)

end Request

/-- One fixed verifier for all inputs, with cost and rank bounds
in the original explicit label length. -/
theorem polynomial_verifier :
    ∃ (c : Code) (q : Poly), ∀ w : Buf,
      (∀ z : Buf, c.cost (initial (witnessTape w z)) ≤ q.atN w.size ∧
        (c.val (initial (witnessTape w z)) = 1 ↔ Witness.verify w z = true)) ∧
      (accepts w ↔ ∃ z : Buf, z.size ≤ 2*w.size ∧ (∀ a ∈ z, a < z.size) ∧
        c.val (initial (witnessTape w z)) = 1) := by
  let d : Request (Buf × Buf) := ⟨Prod.fst,Prod.snd,fun _ _ => 0⟩
  obtain ⟨c,h⟩ := d.correct
  refine ⟨c,c.bound.comp (.add (.mul (.const 2) .id) (.const 3)),?_⟩
  intro w
  have iff (z) : c.val (initial (witnessTape w z)) = 1 ↔ Witness.verify w z = true := by
    have e : c.val (initial (witnessTape w z)) = flag (Witness.verify w z = true) := h (w,z)
    rw [e,flag_one]
  constructor
  · intro z
    rw [Poly.subst]
    exact ⟨c.polynomial (witness_bound w z),iff z⟩
  · rw [Witness.verify_iff]
    constructor
    · rintro ⟨z,v⟩
      have b := Witness.linear _ _ v
      exact ⟨z,b.2.1,b.2.2,(iff z).mpr v⟩
    · rintro ⟨z,_,_,v⟩
      exact ⟨z,(iff z).mp v⟩

end ThreeRows.Bounded
