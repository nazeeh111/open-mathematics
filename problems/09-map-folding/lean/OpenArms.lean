import PulseBanks

/-! Cutting at an outermost column leaves two arms. Each starts
on the negative side and returns on the positive side when read
away from the cut. -/
namespace Morgan.DiskWords

def Arm (x : Word) := Upper (2::x)

theorem arm_of_weave {x : Word} {u v : List Pulse} (h : Track 1 x 0 v)
    (m : Weave u v) (a : ∀ t ∈ u, High t) : Arm x :=
  m.upper a (Track.pre (x:=[2]) (.up .nil) h)

theorem Arm.openUp {x : Word} (h : Arm x) :
    ∃ p q, Floor p ∧ Upper q ∧ x=p++3::q := by
  have k := (show Upper (2::x) from h).rev
  rw [List.reverse_cons] at k
  obtain ⟨u,w,t,a,m,e⟩ := k.endsC rfl
  exact ⟨w,u.reverse,m.floor,a.rev,by simpa using congrArg List.reverse e⟩

def Separated (w : Word) :=
  ∃ x y, Floor x ∧ Upper y ∧ ∃ z, Floor z ∧ w=x++3::(y++3::z)

theorem Arm.combine {x y : Word} (h : Arm x) (m : Arm y) : Separated (x++y.reverse) := by
  obtain ⟨l,r,a,b,rfl⟩ := h.openUp
  obtain ⟨p,q,c,d,rfl⟩ := m.openUp
  obtain ⟨_,z⟩ := c.loose
  exact ⟨l,_,a,b.join d.rev,p.reverse,z.rev.floor,by simp⟩

theorem Separated.of_weave {x : Word} {u v : List Pulse} (h : Track 1 x (-1) v)
    (m : Weave u v) (a : ∀ t ∈ u, High t) : Separated x := by
  have t : Track 0 ((2::x)++[2]) 0 v :=
    h.pad (w:=[2]) (.up .nil) (.up .nil)
  obtain ⟨p,q,_,b,c,e⟩ := (m.upper a t).endsC rfl
  have ne : p ≠ [] := by rintro rfl; simp at e
  obtain ⟨s,d,rfl⟩ := peel_first e.symm ne
  subst p
  obtain ⟨l,r,y,z,rfl⟩ := (show Arm s from b).openUp
  exact ⟨l,r,y,z,q.reverse,c.rev.floor,by simp⟩

end Morgan.DiskWords
