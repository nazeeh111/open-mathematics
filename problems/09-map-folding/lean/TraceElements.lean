import TraceCancel

/-! Some elementary consequences of free cancellation.
These statements apply also to paths which revisit a vertex. -/
namespace Morgan.Trace

variable {a b : Letter} {l u v w : Path}

def coord (w : Path) (k : Nat) : Int := (w.map (fun x => x k)).sum

@[simp] theorem coord_nil (k : Nat) : coord [] k=0 := rfl
@[simp] theorem coord_cons (a : Letter) (w : Path) (k : Nat) :
    coord (a::w) k=a k+coord w k := rfl

@[simp] theorem coord_append (u v : Path) (k : Nat) :
    coord (u++v) k=coord u k+coord v k := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih,Int.add_assoc]

@[simp] theorem coord_inverse (w : Path) (k : Nat) :
    coord (inverse w) k= -coord w k := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih,back];omega

theorem Closed.balanced (h : Closed w) (k : Nat) : coord w k=0 := by
  induction h with
  | nil => rfl
  | still => simp [zero]
  | pair a _ ih => simp [ih,back]; omega
  | append _ _ ih jh => simp [ih,jh]

theorem Closed.conjugate (h : Closed w) (u : Path) :
    Closed (u++w++inverse u) := by
  have t := (round_trip u).rotate.append h
  simpa using (show Closed (inverse u++(u++w)) by simpa using t).rotate

theorem Closed.shrink (h : Closed (u++w++inverse u)) : Closed w := by
  have t := (h.rotate)
  rw [← List.append_assoc] at t
  exact (round_trip u).rotate.prefix t

theorem Closed.inside (a : Closed u) (h : Closed (v++u++w)) :
    Closed (v++w) := by
  have t := h.rotate
  rw [← List.append_assoc] at t
  exact (a.suffix t).rotate

theorem Closed.expand (h : Closed (v++w)) (a : Closed u) :
    Closed (v++u++w) := by
  have t := (h.rotate.append a).rotate
  simpa using (show Closed ((u++w)++v) by simpa using t).rotate

theorem Closed.image (h : Closed l) (f : Letter → Letter)
    (e : f zero=zero) (d : ∀ a, f (back a)=back (f a)) : Closed (l.map f) := by
  induction h with
  | nil => exact .nil
  | still => simp only [List.map_cons,List.map_nil,e]; exact .still
  | pair a _ ih => simpa [d] using Closed.pair (f a) ih
  | append _ _ ih jh => simpa using ih.append jh

def Irreducible (w : Path) :=
  Closed w ∧ ∀ u v, w=u++v → Closed u → u=[] ∨ v=[]

theorem Irreducible.boundaries (h : Irreducible (a::v++[b])) :
    a≠zero ∧ b=back a ∧ Closed v := by
  have u : a≠zero := by
    rintro rfl
    have z := h.2 [zero] (v++[b]) rfl .still
    simp at z
  rcases h.1.first with ⟨e,_⟩|⟨x,y,t,f,_⟩
  · contradiction
  change v++[b]=x++back a::y at t
  have m := (h.2 (a::x++[back a]) y (by simp [t]) (.pair a f)).resolve_left
    (by simp)
  subst y
  obtain ⟨rfl,e⟩ := List.append_inj' t rfl
  exact ⟨u,List.singleton_inj.mp e,f⟩

#print axioms Closed.balanced
#print axioms Irreducible.boundaries

end Morgan.Trace
