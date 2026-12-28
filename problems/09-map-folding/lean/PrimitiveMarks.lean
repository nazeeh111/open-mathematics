import InnerArms

/-! The two terminal charges cancel. When the two directions
are different their compass letters agree. Neither fact requires
a height hypothesis on the section. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


theorem Coupled.total_direction (d : r.Coupled i j) (g : r.Good) (h : r.TotalLaw) :
    r.dir i=true ∧ r.dir j=false ∧ r.weight j = -r.weight i :=
  ⟨d.pair.1,d.pair.2.1.2,(g.only_negative_child d.left d.pulse h d.right d.pair.2.1 d.pair.2.2).2⟩

theorem Coupled.total_reverse (d : r.Coupled i j) (g : r.Good) (h : r.TotalLaw) :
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
    have := (d.total_direction g h).2.2
    exact (nonzero_weight r j (by omega)).elim
  exact w

theorem Coupled.total_same (d : r.Coupled i j) (g : r.Good) (h : r.TotalLaw) :
    r.read i (i+1)=r.read j (j+1) := by
  have m := g.onSame (Nat.le_of_lt d.left) (Nat.le_of_lt d.right) d.goes.1
  have f := d.pulse
  have q := g.child d.left d.right d.pulse d.goes.2
  obtain ⟨p,s,_⟩ := d.total_direction g h
  obtain ⟨a,b⟩ := d.total_reverse g h
  have e := g.anti d.left d.right d.pulse a b
  unfold straight at f q
  simp only [read,glyph,← f,← q,p,s,side,e] at m ⊢
  revert m
  cases r.face i <;> cases r.face j <;>
    by_cases z : r.wall i false < r.wall (i+1) false <;> simp [z]

theorem PrimitivePath.fork_opposed (c : r.PrimitivePath) (f0 : r.Siblings 0 (r.len-1)) : r.weight (r.len-1) = -r.weight 0 := by
  obtain ⟨k,l,h,t,p,q,m⟩ := f0
  let f := fun i => if i=0 then r.weight 0 else 0
  let g := fun i => if i=r.len-1 then r.weight (r.len-1) else 0
  have b := c.bound
  have w := c.good.sum_of_ports l h c.totals (fun i => f i+g i) (by
    intro i u d
    rcases m i u d with rfl|rfl
    · simp [f,g,show 0≠r.len-1 by omega]
    simp [f,g,show r.len-1≠0 by omega]) (by
    intro i _ d
    have y : i≠0 := by rintro rfl; contradiction
    have z : i≠r.len-1 := by rintro rfl; contradiction
    simp [f,g,y,z])
  have x : total f r.len=r.weight 0 := by
    rw [total_one (f:=f) c.ends.1 (fun _ _ n => if_neg n)]; exact if_pos rfl
  have y : total g r.len=r.weight (r.len-1) := by
    rw [total_one (f:=g) (by omega : r.len-1<r.len) (fun _ _ n => if_neg n)]; exact if_pos rfl
  rw [total_plus,x,y,if_neg (by simp [t])] at w
  omega

theorem PrimitivePath.terminal_data (c : r.PrimitivePath) :
    r.weight (r.len-1) = -r.weight 0 ∧
    ((r.dir 0=false ∧ r.dir (r.len-1)=false) ∨
      (r.dir 0≠r.dir (r.len-1) ∧ r.read 0 1 = r.read (r.len-1) r.len)) := by
  have h := c.bound
  have z := c.ends.1
  have m : r.len-1<r.len := by omega
  rcases c.ends_pair with p|p|p
  · have a : r.Coupled 0 (r.len-1) := ⟨z,m,c.first,p⟩
    obtain ⟨g,t,s⟩ := a.total_direction c.good c.totals
    have e := a.total_same c.good c.totals
    rw [Nat.sub_add_cancel z] at e
    exact ⟨s,.inr ⟨by rw [g,t];decide,e⟩⟩
  · have a : r.Coupled (r.len-1) 0 := ⟨m,z,c.ends.2,p⟩
    obtain ⟨g,t,s⟩ := a.total_direction c.good c.totals
    have e := a.total_same c.good c.totals
    rw [Nat.sub_add_cancel z] at e
    exact ⟨by omega,.inr ⟨by rw [g,t];decide,e.symm⟩⟩
  have d := c.fork_opposed p
  obtain ⟨_,_,_,_,a,b,_⟩ := p
  exact ⟨d,.inl ⟨a.2,b.2⟩⟩

theorem PrimitiveWindow.terminal_data (w : r.PrimitiveWindow i j) (c : r.Core) :
    r.weight j = -r.weight i ∧
    ((r.dir i=false ∧ r.dir j=false) ∨
      (r.dir i≠r.dir j ∧ r.read i (i+1) = r.read j (j+1))) := by
  have b := w.lt
  have h := (w.path c).terminal_data
  change r.weight (i+(j+1-i-1)) = -r.weight (i+0) ∧
    ((r.dir (i+0)=false ∧ r.dir (i+(j+1-i-1))=false) ∨
    (r.dir (i+0)≠r.dir (i+(j+1-i-1)) ∧
     r.read (i+0) (i+1)=r.read (i+(j+1-i-1)) (i+(j+1-i)))) at h
  rw [Nat.add_zero,show i+(j+1-i-1)=j by omega,
    Nat.add_sub_of_le (by omega : i≤j+1)] at h
  exact h

#print axioms PrimitiveWindow.terminal_data
end Morgan.Bank.Road
