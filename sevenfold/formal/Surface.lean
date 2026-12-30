import Eight

/-! The ordinary directed unit edges on the surface of a cuboid.
At a vertex in the interior of a face the two tangential directions have
two choices each. On a ridge the ridge direction has two choices and the
others have one each. At a corner all three directions have one choice. -/
namespace Nets.Grid

def inBox (d : Box) (p : Pt) := p.x≤d.a ∧ p.y≤d.b ∧ p.z≤d.c
def surface (d : Box) (p : Pt) :=
  inBox d p ∧ (axis d.a p.x ∨ axis d.b p.y ∨ axis d.c p.z)
def nextTo (i j : Nat) := i+1=j ∨ j+1=i

instance (d x : Nat) : Decidable (axis d x) := by unfold axis; infer_instance

def stepX (d : Box) (p q : Pt) :=
  nextTo p.x q.x ∧ p.y=q.y ∧ p.z=q.z ∧ (axis d.b p.y ∨ axis d.c p.z)
def stepY (d : Box) (p q : Pt) :=
  nextTo p.y q.y ∧ p.x=q.x ∧ p.z=q.z ∧ (axis d.a p.x ∨ axis d.c p.z)
def stepZ (d : Box) (p q : Pt) :=
  nextTo p.z q.z ∧ p.x=q.x ∧ p.y=q.y ∧ (axis d.a p.x ∨ axis d.b p.y)
def unitEdge (d : Box) (p q : Pt) :=
  inBox d p ∧ inBox d q ∧ (stepX d p q ∨ stepY d p q ∨ stepZ d p q)

theorem unitEdge.swap {d : Box} {p q : Pt} (h : unitEdge d p q) : unitEdge d q p := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨b,a,?_⟩
  rcases c with ⟨u,f,g,k⟩ | ⟨u,f,g,k⟩ | ⟨u,f,g,k⟩
  · exact Or.inl ⟨Or.symm u,f.symm,g.symm,by rwa [← f,← g]⟩
  · exact Or.inr (Or.inl ⟨Or.symm u,f.symm,g.symm,by rwa [← f,← g]⟩)
  · exact Or.inr (Or.inr ⟨Or.symm u,f.symm,g.symm,by rwa [← f,← g]⟩)

theorem unitEdge.close {d : Box} {p q : Pt} (h : unitEdge d p q) :
    near 1 p q ∧ p≠q := by
  obtain ⟨_,_,c⟩ := h
  constructor
  · unfold near
    rcases c with u|u|u <;> simp only [stepX,stepY,stepZ,nextTo] at u <;> omega
  · intro e; subst q
    rcases c with u|u|u <;> simp only [stepX,stepY,stepZ,nextTo] at u <;> omega

def moves (d i : Nat) (go : Nat → Pt) : List Pt :=
  (if i=0 then [] else [go (i-1)]) ++ (if i=d then [] else [go (i+1)])

def stars (d : Box) (p : Pt) : List Pt :=
  (if axis d.b p.y ∨ axis d.c p.z then moves d.a p.x (fun t => ⟨t,p.y,p.z⟩) else []) ++
  (if axis d.a p.x ∨ axis d.c p.z then moves d.b p.y (fun t => ⟨p.x,t,p.z⟩) else []) ++
  (if axis d.a p.x ∨ axis d.b p.y then moves d.c p.z (fun t => ⟨p.x,p.y,t⟩) else [])

theorem moves_length (d i : Nat) (pos : 0<d) (f : Nat → Pt) :
    (moves d i f).length=if axis d i then 1 else 2 := by
  unfold moves axis
  split <;> split <;> simp only [List.length_append,List.length_nil,List.length_cons]
    <;> split <;> omega

theorem stars_length {d : Box} {p : Pt} (h : Sorted d) (v : surface d p) :
    (stars d p).length = if corner d p then 3 else 4 := by
  obtain ⟨ha,hb,hc⟩ := h
  have b : 0<d.b := by omega
  have c : 0<d.c := by omega
  have a := v.2
  unfold stars
  by_cases x : axis d.a p.x <;> by_cases y : axis d.b p.y <;>
      by_cases z : axis d.c p.z <;>
    simp [corner,x,y,z,moves_length d.a _ ha,moves_length d.b _ b,
          moves_length d.c _ c] at a ⊢

theorem star_edge {d : Box} {p q : Pt} (hp : inBox d p) :
    q ∈ stars d p ↔ unitEdge d p q := by
  have mem : ∀ {h : Prop} [Decidable h] {x : List Pt},
      q ∈ (if h then x else []) ↔ h ∧ q∈x := by
    intro h _ x; split <;> simp_all
  unfold stars
  simp only [List.mem_append,mem,moves,List.mem_ite_nil_left,List.mem_singleton]
  cases p; cases q
  simp only [unitEdge,inBox,stepX,stepY,stepZ,nextTo,Pt.mk.injEq] at hp ⊢
  constructor
  · rintro ((⟨h,e⟩ | ⟨h,e⟩) | ⟨h,e⟩)
    · exact ⟨hp,by omega,Or.inl ⟨by omega, by omega, by omega,h⟩⟩
    · exact ⟨hp,by omega,Or.inr (Or.inl ⟨by omega,by omega,by omega,h⟩)⟩
    · exact ⟨hp,by omega,Or.inr (Or.inr ⟨by omega,by omega,by omega,h⟩)⟩
  · rintro ⟨_,h,⟨e,u,v,b⟩|⟨e,u,v,b⟩|⟨e,u,v,b⟩⟩
    · exact Or.inl (Or.inl ⟨b,by omega⟩)
    · exact Or.inl (Or.inr ⟨b,by omega⟩)
    · exact Or.inr ⟨b,by omega⟩

theorem moves_unique (d i : Nat) {f : Nat → Pt}
    (inj : ∀ x y, f x=f y → x=y) : (moves d i f).Nodup := by
  unfold moves
  split <;> split <;> simp
  intro e
  have := inj _ _ e
  omega

theorem distinctLists {u v : List Pt} (a : u.Nodup) (b : v.Nodup)
    (diff : ∀ j, j∈u → j∈v → False) : (u++v).Nodup := by
  exact List.pairwise_append.mpr ⟨a,b,fun x hx y hy e => diff x hx (e.symm ▸ hy)⟩

theorem stars_unique (d : Box) (p : Pt) : (stars d p).Nodup := by
  have nd : ∀ {h : Prop} [Decidable h] {d i : Nat} {f : Nat → Pt},
      (∀ x y, f x=f y → x=y) →
        (if h then moves d i f else []).Nodup := by
    intro h _ d i f inj
    split
    · exact moves_unique d i inj
    · simp
  have mem : ∀ {h : Prop} [Decidable h] {x : List Pt} {q : Pt},
      q ∈ (if h then x else []) ↔ h ∧ q∈x := by
    intro h _ x q; split <;> simp_all
  unfold stars
  refine distinctLists (distinctLists (nd (by simp)) (nd (by simp)) ?_) (nd (by simp)) ?_
  · intro q a b
    simp only [mem,moves,List.mem_ite_nil_left,List.mem_append,List.mem_singleton] at a b
    cases q
    simp only [Pt.mk.injEq] at a b
    omega
  · intro q a b
    simp only [mem,moves,List.mem_ite_nil_left,List.mem_append,List.mem_singleton] at a b
    cases q
    simp only [Pt.mk.injEq] at a b
    omega

end Nets.Grid
