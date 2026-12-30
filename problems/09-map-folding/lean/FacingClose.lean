import FirstDivision

/-! Close the intervening turns of two successive straight steps when the negative step encloses the facing arm of the positive one. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


theorem Good.reverse_contact (g : r.Good) (l : i ≤ r.len) (u : j ≤ r.len)
    (p : r.side j = !r.side i) (s : r.dir i=false) (t : r.dir j=true)
    (h : r.contains i j) : r.bridge i j ∧ r.bridge j i ∧ r.read i j=3 ∧ r.read j i=3 := by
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
  refine ⟨?_,?_,?_,?_⟩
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


theorem successive.no_internal (s : r.successive i j) (l : i<k) (u : k<j) :
    ¬r.straight k := by
  intro b
  have h := s.2.2.2.2 _ (Nat.lt_trans u s.2.1) b
  omega

/-- A turn on the common page cannot separate the two walls
to be joined, since a turn does not pass through the outer step. -/
theorem successive.clear_join (s : r.successive i j) (g : r.Good)
    (a : r.transit i j ∨ r.transit j i) (l : i<k) (u : k<j) (p : k%2=i%2) :
    r.clears j (i+1) k := by
  have v := s.2.1
  have m := s.2.2.1
  have n := s.2.2.2.1
  have f := s.no_internal l u
  have o := Nat.lt_trans u v
  have d := Nat.lt_trans l o
  have same : j%2=i%2 := a.elim (fun e => e.1.symm) (fun e => e.1)
  intro b z
  rcases a with a|a
  · have y : r.clearOf k i :=
      ⟨by omega,fun h => f (g.child d o m h.2)⟩
    have t := g.faceTogether (a:=z) (b:=b) d v o m p.symm y (.inr a)
    have w := g.openBand (a:=z) d o m p.symm y
    apply swap (t.1.symm.trans (w false b)) <;>
      apply g.ne <;> first | omega | exact .inl (by omega)
  have y : r.clearOf k j :=
    ⟨by omega,fun h => f (g.child v o n h.2)⟩
  have t := g.faceTogether (a:=z) (b:=b) v d o n (a.1.trans p.symm) y (.inr a)
  have w := g.openBand (a:=z) v o n (a.1.trans p.symm) y
  apply swap ((w.first b).symm.trans t.2) <;>
    apply g.ne <;> first | omega | exact .inl (by omega)

def FacingDown (r : Road) (i j : Nat) :=
  (r.transit i j ∧ r.dir i=false ∧ r.dir j=true ∧ r.contains (i+1) j) ∨
  (r.transit j i ∧ r.dir j=false ∧ r.dir i=true ∧ r.contains j (i+1))

theorem FacingDown.close (f : r.FacingDown i j) (g : r.Good) (s : r.successive i j) :
    r.Closing i j ∧ r.read j (i+1)=3 := by
  have l := s.1
  have v := s.2.1
  have d := Nat.lt_trans l v
  have h : r.dir (i+1)=r.dir i := s.2.2.1.symm
  have p : i%2=j%2 := f.elim (fun t => t.1.1) (fun t => t.1.1.symm)
  have e : r.side (i+1) = !r.side j := by
    rw [g.flip d,g.onSame (Nat.le_of_lt d) (Nat.le_of_lt v) p]
  have b : r.bridge j (i+1) ∧ r.read j (i+1)=3 := by
    rcases f with ⟨_,m,n,q⟩|⟨_,m,n,q⟩
    · have z := g.reverse_contact d (Nat.le_of_lt v) (by simp [e]) (h.trans m) n q
      exact ⟨z.2.1,z.2.2.2⟩
    have z := g.reverse_contact (Nat.le_of_lt v) d e m (h.trans n) q
    exact ⟨z.1,z.2.2.1⟩
  exact ⟨⟨by omega,v,p,e,b.1,fun _ => s.clear_join g (f.imp And.left And.left)⟩,b.2⟩

#print axioms FacingDown.close

end Morgan.Bank.Road
