import CommonFace
import OnlyTransit

namespace Morgan.Bank.Road
open Comb Arches

variable {r : Road} {i j k : Nat}

structure Contact (r : Road) (i j : Nat) : Prop where
  to_out : r.bridge i j
  to_in : r.bridge j i
  mark : r.read i j = 2
  back : r.read j i = 2

theorem Contact.reverse (e : r.Contact i j) : r.Contact j i :=
  ⟨e.to_in,e.to_out,e.back,e.mark⟩

theorem Good.contact (g : r.Good) (l : i ≤ r.len) (u : j ≤ r.len)
    (p : r.side j = !r.side i) (s : r.dir i=true) (t : r.dir j=false)
    (h : r.contains i j) : r.Contact i j := by
  have x := g.ne (a:=true) (b:=false) l l (.inr (by decide))
  have y := g.ne (a:=true) (b:=false) u u (.inr (by decide))
  have e : r.face i = r.face j := by
    unfold side at p
    rw [s,t] at p
    revert p
    cases r.face i <;> cases r.face j <;> decide
  have m : (r.wall i true < r.wall i false ↔ r.wall j true < r.wall j false) := by
    simpa [face] using e
  have w : (r.wall i false < r.wall j false ∧ r.wall j false < r.wall j true ∧
      r.wall j true < r.wall i true) ∨ (r.wall i true < r.wall j true ∧
      r.wall j true < r.wall j false ∧ r.wall j false < r.wall i false) := by
    unfold contains lo hi at h
    omega
  constructor
  · unfold bridge Apart inside; omega
  · unfold bridge Apart inside; omega
  · unfold read face
    rcases w with ⟨a,b,c⟩|⟨a,b,c⟩
    · simp [s,t,a,show ¬r.wall i true < r.wall i false by omega,glyph]
    simp [s,t,show ¬r.wall i false < r.wall j false by omega,show r.wall i true < r.wall i false by omega,glyph]
  unfold read face
  rcases w with ⟨a,b,c⟩|⟨a,b,c⟩
  · simp [s,t,show ¬r.wall j false < r.wall i false by omega,show ¬r.wall j true < r.wall j false by omega,glyph]
  simp [s,t,b,c,glyph]

def Twin (r : Road) (i j : Nat) := r.Only i j ∨ r.Only j i

theorem Twin.page (d : r.Twin i j) : i%2=j%2 :=
  d.elim (fun t => t.goes.1) (fun t => t.goes.1.symm)

theorem Twin.bounds (d : r.Twin i j) : i<r.len ∧ j<r.len :=
  d.elim (fun t => ⟨t.left,t.right⟩) (fun t => ⟨t.right,t.left⟩)

theorem Only.hooks (d : r.Only i j) (g : r.Good) (h : r.Active) :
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

theorem Twin.hooks (d : r.Twin i j) (g : r.Good) (h : r.Active) :
    r.Contact i (j+1) ∧ r.Contact j (i+1) := by
  rcases d with d|d
  · exact d.hooks g h
  exact (d.hooks g h).symm

theorem Only.links (d : r.Only i j) (g : r.Good) (l : k<r.len)
    (p : k%2=i%2) (x : k≠i) (y : k≠j) :
    r.clears i (j+1) k ∧ r.clears j (i+1) k := by
  have s : r.clearOf k i := ⟨x,fun v => y (d.only k l v)⟩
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
