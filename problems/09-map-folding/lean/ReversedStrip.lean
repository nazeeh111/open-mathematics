import BendSite

namespace Morgan.Stack
open Arches Sweep

def InBand (b : Wall) (x : Nat) := b.lo ≤ x ∧ x ≤ b.hi

def reflect (h : Nat → Nat) (v : Wall) : Wall := ⟨h v.hi,h v.lo,!v.page⟩

structure Mirror (b : Wall) (d : Int) (z : Nat) (f h : Nat → Nat) : Prop where
  inc : Strict f
  rev : ∀ {x y}, InBand b x → InBand b y → x < y → h y < h x
  near : ∀ x, InBand b x → Near f z (h x)
  out : ∀ x, InBand b x → if right d b.page then f z < h x else h x < f z
  more : ∃ k, Near f z k ∧ ∀ x, InBand b x → if right d b.page then h x < k else k < h x

variable {P Q : Pages} {a b c : Wall} {d : Int} {z x y : Nat} {f h : Nat → Nat}

theorem mirror_exists (b : Wall) (d : Int) (z : Nat) : ∃ f h, Mirror b d z f h := by
  obtain ⟨f,t⟩ := space (b.hi+4)
  have lt := t.start z
  by_cases r : right d b.page = true
  · let u x := f z + (b.hi+2) - x
    refine ⟨f,u,⟨t.strict,?_,?_,?_,f z+(b.hi+3),t.near (by omega) (by omega),?_⟩⟩
    · intro x y a k _
      unfold InBand at a k
      unfold u
      omega
    · intro x a; unfold InBand at a
      apply t.near <;> unfold u <;> omega
    · intro x a; unfold InBand at a
      rw [if_pos r]; unfold u; omega
    intro x a
    rw [if_pos r]; unfold u; omega
  let u x := f z - (x+2)
  refine ⟨f,u,⟨t.strict,?_,?_,?_,f z-(b.hi+3),t.near (by omega) (by omega),?_⟩⟩
  · intro x y a k _
    unfold InBand at a k
    unfold u
    omega
  · intro x a; unfold InBand at a
    apply t.near <;> unfold u <;> omega
  · intro x a; unfold InBand at a
    rw [if_neg r]; unfold u; omega
  intro x a; unfold InBand at a
  rw [if_neg r]; unfold u; omega

def sheet (P : Pages) (b : Wall) (f h : Nat → Nat) : Pages :=
  fun p i j => p = b.page ∧ ∃ x, InBand b x ∧ Room P b.page x b.lo ∧ i = f x ∧ j = h x

theorem ends (ok : b.ok) : InBand b b.lo ∧ InBand b b.hi :=
  ⟨⟨Nat.le_refl _,Nat.le_of_lt ok⟩,Nat.le_of_lt ok,Nat.le_refl _⟩

theorem Mirror.ordered (m : Mirror b d z f h) (lx : InBand b x) (ly : InBand b y) (l : x ≤ y) :
    h y ≤ h x := by
  by_cases e : x = y
  · subst x; omega
  exact Nat.le_of_lt (m.rev lx ly (by omega))

theorem Mirror.atSide (m : Mirror b d z f h)
    (s : if right d b.page then b.hi ≤ z else z ≤ b.lo) (lx : InBand b x) (ly : InBand b y) :
    if right d b.page then f x < h y else h y < f x := by
  have k := m.out y ly
  obtain ⟨u,v⟩ := lx
  have l := Strict.lt m.inc (a := z) (b := x)
  have r := Strict.lt m.inc (a := x) (b := z)
  split at s <;> rename_i e
  · rw [if_pos e] at k ⊢; omega
  rw [if_neg e] at k ⊢; omega

theorem Mirror.parallel (m : Mirror b d z f h)
    (s : if right d b.page then b.hi ≤ z else z ≤ b.lo) : Plane (sheet P b f h) := by
  rintro _ _ _ _ _ ⟨_,x,bx,_,rfl,rfl⟩ ⟨_,y,by',_,rfl,rfl⟩
  have xy := m.atSide s bx by'
  have yx := m.atSide s by' bx
  have xx := m.atSide s bx bx
  have yy := m.atSide s by' by'
  have l := Strict.lt m.inc (a := x) (b := y)
  have r := Strict.lt m.inc (a := y) (b := x)
  unfold Apart inside
  by_cases e : x = y
  · subst y; omega
  rcases Nat.lt_or_gt_of_ne e with l1|l1
  · have := m.rev bx by' l1
    cases sw : right d b.page <;> simp only [sw,if_true,if_false,Bool.false_eq_true] at xy yx xx yy <;> omega
  have := m.rev by' bx l1
  cases sw : right d b.page <;> simp only [sw,if_true,if_false,Bool.false_eq_true] at xy yx xx yy <;> omega

theorem Mirror.draw (m : Mirror b d z f h)
    (s : if right d b.page then b.hi ≤ z else z ≤ b.lo)
    (r : Room P b.page b.lo z) (p : Plane P) :
    Plane (union (lift f P) (sheet P b f h)) := by
  have liftPlane : Plane (lift f P) := by
    rintro _ _ _ _ _ ⟨i,j,ij,rfl,rfl⟩ ⟨x,y,xy,rfl,rfl⟩
    simpa only [Apart,inside,Strict.lt m.inc] using p ij xy
  intro a i j u v ij uv
  refine Plane.add (P := lift f P) (Q := sheet P b f h) liftPlane (m.parallel s) ?_ ij uv
  rintro _ _ _ ⟨rfl,x,bx,t,rfl,rfl⟩
  exact Room.near (Room.trans t r) (Strict.near m.inc x) (m.near _ bx)

theorem Mirror.land (m : Mirror b d z f h) (ok : b.ok) :
    Land b d z f (reflect h b) (sheet P b f h) := by
  obtain ⟨le,ri⟩ := ends ok
  obtain ⟨t,k,g⟩ := m.more
  refine ⟨m.inc,?_,m.rev le ri ok,rfl,m.near _ ri,m.near _ le,⟨t,k,?_⟩,?_,fun a => a.1⟩
  · have := m.out b.hi ri
    have := m.out b.lo le
    cases v : right d b.page <;> simp_all [reflect]
  · have := g b.hi ri
    have := g b.lo le
    cases v : right d b.page <;> simp_all [reflect]
  rintro _ _ _ ⟨_,x,bx,_,rfl,rfl⟩
  have := m.ordered le bx bx.1
  have := m.ordered bx ri bx.2
  have := Strict.lt m.inc (a := x) (b := b.lo)
  have := Strict.lt m.inc (a := b.hi) (b := x)
  unfold InBand at bx
  simp only [zoneL,zoneR,reflect]
  omega

theorem Mirror.together (m : Mirror b d z f h) (lx : InBand b x) (ly : InBand b y) :
    Room (union (lift f P) (sheet P b f h)) (!b.page) (h x) (h y) := by
  apply Room.add (Q := sheet P b f h)
  · apply Room.window (m.near _ lx) (m.near _ ly)
    have := m.out x lx
    have := m.out y ly
    cases v : right d b.page <;> simp_all
  rintro _ _ ⟨e,_⟩
  cases v : b.page <;> simp [v] at e

theorem Mirror.separate (m : Mirror b d z f h) {u : Wall}
    (ok : u.ok) (l : InBand b a.lo) (r : InBand b a.hi) (t : a.ok) :
    Distinct (u.map f) (reflect h a) := by
  refine beside ok m.inc (m.rev l r t) (m.near _ r) (m.near _ l) ?_
  have := m.out a.lo l
  have := m.out a.hi r
  cases v : right d b.page <;> simp_all

theorem Mirror.distinct (m : Mirror b d z f h) (l : InBand b a.lo) (r : InBand b a.hi)
    (u : InBand b c.lo) (v : InBand b c.hi) (t : Distinct a c) :
    Distinct (reflect h a) (reflect h c) := by
  rcases t with e|e|e|e
  · exact .inr (.inl (m.rev r u e))
  · exact .inl (m.rev v l e)
  · exact .inr (.inr (.inl ⟨m.rev v r e.2,m.rev l u e.1⟩))
  exact .inr (.inr (.inr ⟨m.rev r v e.2,m.rev u l e.1⟩))

end Morgan.Stack
