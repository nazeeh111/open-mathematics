import GateTree
import WallParity

/-! Comparing both choices of a row detects strict ancestors and strict
descendants separately. This is the only geometric input to pairing events. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}


theorem flipRow (g : q.gate i) (f : q.gate j) (d : i≠j) (t : Bool) :
    (belowGate q.B q.w false t i j ^^ belowGate q.B q.w true t i j) = flag (q.above i j) := by
  unfold belowGate
  rw [← onPage.add]
  by_cases p : i%2=j%2
  · unfold onPage
    rw [if_pos p,xorbool,eqflag]
    have e := distinct g f p d
    have h := mid.cut (q.ok.ne (s:=false) (t:=t) g.edge.left f.edge.left (.inl e))
      (q.ok.ne (s:=true) (t:=t) g.edge.left f.edge.left (.inl e))
    rw [← h]
    exact (q.ok.inside g.edge.left f.edge.left t).trans
      ⟨fun z => ⟨g,f,p,z⟩,fun z => z.ins⟩
  unfold onPage
  rw [if_neg p,eq_comm,no]
  exact fun z => p z.page

theorem flipTest (g : q.gate i) (f : q.gate j) (d : i≠j) (s : Bool) :
    (belowGate q.B q.w s false i j ^^ belowGate q.B q.w s true i j) = flag (q.above j i) := by
  unfold belowGate
  rw [← onPage.add]
  by_cases p : i%2=j%2
  · have e := (distinct g f p d).symm
    unfold onPage
    rw [if_pos p,insideBit (q.ok.ne f.edge.left g.edge.left (.inl e))
      (q.ok.ne f.edge.left g.edge.left (.inl e)),eqflag]
    exact (q.ok.inside f.edge.left g.edge.left s).trans
      ⟨fun z => ⟨f,g,p.symm,z⟩,fun z => z.ins⟩
  unfold onPage
  rw [if_neg p,eq_comm,no]
  exact fun z => p z.page.symm

theorem ancestors (v : q.visit i j) (r : q.visit k l) (d : i≠k) :
    (flag (q.above i k) ^^ flag (q.above j k)) =
      (flag (q.above i l) ^^ flag (q.above j l)) := by
  have := v.apart r d
  have := v.lt;have := r.lt
  rw [← flipRow (q:=q) v.left r.left d false,← flipRow (q:=q) v.right r.left (by omega) false,
    ← flipRow (q:=q) v.left r.right (by omega) false,
    ← flipRow (q:=q) v.right r.right (by omega) false,
    quad,v.parity r q.ok q.band d false false,v.parity r q.ok q.band d true false,quad]

theorem descendants (v : q.visit i j) (r : q.visit k l) (d : i≠k) :
    (flag (q.above k i) ^^ flag (q.above k j)) =
      (flag (q.above l i) ^^ flag (q.above l j)) := by
  have := v.apart r d
  have := v.lt;have := r.lt
  rw [← flipTest (q:=q) v.left r.left d false,← flipTest (q:=q) v.right r.left (by omega) false,
    ← flipTest (q:=q) v.left r.right (by omega) false,
    ← flipTest (q:=q) v.right r.right (by omega) false,
    quad,v.parity r q.ok q.band d false false,v.parity r q.ok q.band d false true,quad]

def path (q : Zone) (i j x : Nat) := flag (q.above i x) ^^ flag (q.above j x)
def mark (q : Zone) (i j x : Nat) := flag (q.weak i x) ^^ flag (q.weak j x)
def back (q : Zone) (i j x : Nat) := flag (q.above x i) ^^ flag (q.above x j)
def down (q : Zone) (i j x : Nat) := flag (q.weak x i) ^^ flag (q.weak x j)

theorem path_eq (e : q.pair x y) (u : q.visit i j) (a : i≠x) (b : i≠y) :
    q.path i j x=q.path i j y := by
  rcases e with e|e
  · exact ancestors u e a
  exact (ancestors u e b).symm

theorem back_eq (e : q.pair x y) (u : q.visit i j) (a : i≠x) (b : i≠y) :
    q.back i j x=q.back i j y := by
  rcases e with e|e
  · exact descendants u e a
  exact (descendants u e b).symm

theorem mark_parent (_g : q.gate x) (u : q.visit i j) :
    q.mark i j (q.parent x) = q.path i j x := by
  have a (i : Nat) (v : q.gate i) : q.weak i (q.parent x) ↔ q.above i x := by
    refine ⟨fun t => ?_,fun t => (parentSpec t).2⟩
    rcases q.parentSpec' x with h|h
    · rw [h] at t
      rcases t with t|t
      · exact False.elim (Nat.ne_of_lt v.lt t)
      exact False.elim (q.noRoot t.bot)
    exact t.through h
  unfold mark path
  rw [a i u.left,a j u.right]

theorem weak_flag (q : Zone) (i x : Nat) :
    flag (q.weak i x) = (flag (q.above i x) ^^ flag (i=x)) := by
  by_cases e : i=x
  · subst i
    rw [yes.mpr (show q.weak x x from .inl rfl),no.mpr (show ¬q.above x x from fun t => t.ne rfl),
      yes.mpr (Eq.refl x)];rfl
  rw [no.mpr e,Bool.xor_false,eqflag,weak,or_iff_right e]

def incident (i j x : Nat) := flag (i=x) ^^ flag (j=x)
theorem mark_path (q : Zone) (i j x : Nat) : q.mark i j x = (q.path i j x ^^ incident i j x) := by
  unfold mark path incident;rw [weak_flag,weak_flag,quad]
theorem down_back (q : Zone) (i j x : Nat) : q.down i j x = (q.back i j x ^^ incident i j x) := by
  unfold down back incident;rw [weak_flag,weak_flag,quad,eq_comm (a:=x) (b:=i),eq_comm (a:=x) (b:=j)]

#print axioms ancestors
#print axioms descendants

end Zone
end

end Ribbon
