import Reflections

namespace Nets
variable {w : Word} {u v0 d : Int} {x y z t : Span}

def Fresh (w : Word) (u v0 d : Int) (l : List Span) (x : Span) : Prop :=
  Guard w u v0 d x ∧ ∀ i ∈ l, ¬x.meets i

theorem Fresh.next {l : List Span} (h : ∃ x, Fresh w u v0 d l x) :
    ∃ x, Fresh w u v0 d l x ∧ ∀ y, Fresh w u v0 d (x::l) y → x.mid < y.mid := by
  obtain ⟨x,hx,r⟩ := min_exists _ (fun q : Span => (q.mid-(u+v0)).toNat) h
  refine ⟨x,hx,?_⟩
  intro y hy
  have f : Fresh w u v0 d l y := ⟨hy.1,fun i hi => hy.2 i (List.mem_cons_of_mem _ hi)⟩
  have lo := hx.1.midLo
  have lo' := hy.1.midLo
  have le := r y f
  have ne : x.mid ≠ y.mid := by
    intro k
    have eq := hx.1.rigid hy.1 k
    apply hy.2 x (by simp)
    exact Or.inl (congrArg Span.a eq.symm)
  omega

def CoversEnds (w : Word) (u v0 d : Int) (l : List Span) :=
  ∀ y, Guard w u v0 d y → ∃ x ∈ l, y.meets x

theorem nofresh {l : List Span} (h : ¬∃ x, Fresh w u v0 d l x) :
    CoversEnds w u v0 d l := by
  intro y hy
  apply Classical.byContradiction
  intro p
  exact h ⟨y,hy,fun x h1 h2 => p ⟨x,h1,h2⟩⟩

theorem threeEnds (w : Word) (u v0 d : Int) :
    ∃ l : List Span, l.length ≤ 3 ∧ CoversEnds w u v0 d l := by
  classical
  by_cases p : ∃ x, Fresh w u v0 d [] x
  · obtain ⟨x,hx,k⟩ := Fresh.next p
    by_cases q : ∃ y, Fresh w u v0 d [x] y
    · obtain ⟨y,hy,m⟩ := Fresh.next q
      by_cases r : ∃ z, Fresh w u v0 d [y,x] z
      · obtain ⟨z,hz,_⟩ := Fresh.next r
        refine ⟨[z,y,x],by simp, nofresh ?_⟩
        rintro ⟨t,ht⟩
        have ft : Fresh w u v0 d [y,x] t :=
          ⟨ht.1,fun i hi => ht.2 i (List.mem_cons_of_mem _ hi)⟩
        have hxy : x.b ≠ y.b := fun e => hy.2 x (by simp) (Or.inr e.symm)
        have hyz : y.a ≠ z.a := fun e => hz.2 y (by simp) (Or.inl e.symm)
        have hyt : y.a ≠ t.a := fun e => ht.2 y (by simp) (Or.inl e.symm)
        have a := forcedLeft hx.1 hy.1 hz.1 (k y hy) (m z hz) hxy hyz
        have b := forcedLeft hx.1 hy.1 ht.1 (k y hy) (m t ft) hxy hyt
        exact ht.2 z (by simp) (Or.inl (b.trans a.symm))
      · exact ⟨[y,x],by simp,nofresh r⟩
    · exact ⟨[x],by simp,nofresh q⟩
  · exact ⟨[],by simp,nofresh p⟩

theorem byEnds {α : Type} (p : α → Span) {V : α → Prop} {b : Nat}
    (ok : ∀ i, V i → Guard w u v0 d (p i))
    (left : ∀ t : Int, Few b (fun i => V i ∧ (p i).a=t))
    (right : ∀ t : Int, Few b (fun i => V i ∧ (p i).b=t)) :
    Few (6*b) V := by
  obtain ⟨l,h,f⟩ := threeEnds w u v0 d
  have cover : Few (l.length*(b+b)) V := by
    apply Few.byList l (fun i x => (p i).meets x)
    · exact fun i hi => f _ (ok _ hi)
    · intro x
      apply ((left x.a).union (right x.b)).mono (Nat.le_refl _)
      rintro i ⟨hi,ha|hb⟩
      · exact Or.inl ⟨hi,ha⟩
      · exact Or.inr ⟨hi,hb⟩
  exact cover.mono (by have := Nat.mul_le_mul_right (b+b) h; omega) (fun _ t => t)

end Nets
