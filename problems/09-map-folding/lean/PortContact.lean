import TerminalBranch

/-! A positive pulse with just one immediate negative child has two
oppositely oriented contacts, one on each side of the cut. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep

structure Coupled (r : Road) (i j : Nat) : Prop where
  left : i<r.len
  right : j<r.len
  pulse : r.straight i
  pair : r.Paired i j

variable {r : Road} {i j k : Nat}

theorem Coupled.goes (d : r.Coupled i j) : r.transit i j := d.pair.2.1.1.1

theorem Coupled.direction (d : r.Coupled i j) (g : r.Good) (h : r.Active) :
    r.dir i=true ∧ r.dir j=false ∧ r.weight j = -r.weight i :=
  ⟨d.pair.1,d.pair.2.1.2,(g.sole_charge d.left d.pulse h d.right d.pair.2.1 d.pair.2.2).2⟩

theorem Coupled.reverse (d : r.Coupled i j) (g : r.Good) (h : r.Active) :
    r.contains i (j+1) ∧ r.contains (i+1) j := by
  rcases d.goes.2 with ⟨a,b⟩|w
  · have s : r.chart.side i=r.chart.side j := by
      have m := g.onSame (Nat.le_of_lt d.left) (Nat.le_of_lt d.right) d.goes.1
      change (if r.dir i = r.face i then (1:Int) else -1) =
        (if r.dir j = r.face j then (1:Int) else -1)
      unfold side at m
      revert m
      cases r.dir i <;> cases r.dir j <;> cases r.face i <;> cases r.face j <;> decide
    have e : r.weight j=r.weight i := by
      simp only [weight,s,g.align d.left d.right d.pulse a b]
    have := (d.direction g h).2.2
    exact (nonzero_weight r j (by omega)).elim
  exact w

theorem Coupled.same (d : r.Coupled i j) (g : r.Good) (h : r.Active) :
    r.read i (i+1)=r.read j (j+1) := by
  have m := g.onSame (Nat.le_of_lt d.left) (Nat.le_of_lt d.right) d.goes.1
  have f := d.pulse
  have q := g.child d.left d.right d.pulse d.goes.2
  obtain ⟨p,s,_⟩ := d.direction g h
  obtain ⟨a,b⟩ := d.reverse g h
  have e := g.anti d.left d.right d.pulse a b
  unfold straight at f q
  simp only [read,glyph,← f,← q,p,s,side,e] at m ⊢
  revert m
  cases r.face i <;> cases r.face j <;>
    by_cases z : r.wall i false < r.wall (i+1) false <;> simp [z]

theorem Coupled.hooks (d : r.Coupled i j) (g : r.Good) (h : r.Active) :
    r.Contact i (j+1) ∧ r.Contact j (i+1) := by
  have x := g.onSame (Nat.le_of_lt d.left) (Nat.le_of_lt d.right) d.goes.1
  obtain ⟨a,b,_⟩ := d.direction g h
  obtain ⟨c,e⟩ := d.reverse g h
  have s : r.dir (i+1)=true := d.pulse.symm.trans a
  have t : r.dir (j+1)=false :=
    (g.child d.left d.right d.pulse d.goes.2).symm.trans b
  refine ⟨g.contact (Nat.le_of_lt d.left) d.right (by rw [g.flip d.right,x]) a t c,?_⟩
  exact (g.contact d.left (Nat.le_of_lt d.right)
    (by rw [g.flip d.left,Bool.not_not,x]) s b e).reverse

theorem Coupled.roof (d : r.Coupled i j) (c : r.Core) :
    r.EqualWind i (j+1) ∧ r.EqualWind (i+1) j := by
  obtain ⟨x,y⟩ := d.reverse c.good c.active
  have a := d.pair.2.1
  have b : r.Door i j i (j+1) :=
    ⟨d.left,d.right,d.pulse,a.1,.inl rfl,.inr rfl,x⟩
  have h : r.Door i j (i+1) j :=
    ⟨d.left,d.right,d.pulse,a.1,.inr rfl,.inl rfl,y⟩
  exact ⟨(b.roof c d.pair.1 (a.negative c.good d.left d.pulse d.right b.foot)).symm,
    (h.roof c (d.pulse.symm.trans d.pair.1) a.2).symm⟩

theorem Coupled.colors (d : r.Coupled i j) (c : r.Core) :
    r.paint i = r.paint j := by
  obtain ⟨a,b,h⟩ := d.direction c.good c.active
  rw [weight_eq,weight_eq,if_pos a,if_neg (by simp [b])] at h
  omega

theorem Coupled.clear (d : r.Coupled i j) (g : r.Good) (l : k<r.len)
    (p : k%2=i%2) (x : k≠i) (f : ¬r.transit i k) :
    r.clears i (j+1) k ∧ r.clears j (i+1) k := by
  have s : r.clearOf k i := ⟨x,f⟩
  have y : k≠j := by rintro rfl;exact f d.goes
  have f (a b : Bool) :=
    g.faceTogether (a:=b) (b:=a) d.left d.right l d.pulse p.symm s (.inr d.goes)
  have e (b : Bool) := g.openBand (a:=b) d.left l d.pulse p.symm s
  have := d.left
  have := d.right
  have := d.goes.1
  constructor
  · intro a b
    apply swap (((e b).first a).symm.trans (f a b).2) <;>
      apply g.ne <;> first | omega | exact .inl (by omega)
  intro a b
  apply swap ((f a b).1.symm.trans (e b false a)) <;>
    apply g.ne <;> first | omega | exact .inl (by omega)

end Morgan.Bank.Road
