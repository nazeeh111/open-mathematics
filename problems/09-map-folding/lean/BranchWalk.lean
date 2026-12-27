import LatestPeel

/-! Extend the nonalternation argument to a straight step whose children
may contain other steps. The gap condition excludes every descendant,
including those below a child. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m x y w u : Nat}

/-- A straight step can have descendants at any depth. -/
structure Branch (r : Road) (p : Nat) : Prop where
  within : p < r.len
  pulse : r.straight p

theorem Fan.branch (f : r.Fan p) : r.Branch p := ⟨f.within,f.pulse⟩

theorem Visit.branchFace (t : r.Visit p i j) (f : r.Branch p) (g : r.Good)
    (l : i<k) (u : k<j) (q : i%2=k%2) (a : x<r.len) (d : r.touch p x)
    (z : limb x y) :
    Apart (r.wall k false) (r.wall (k+1) false) (r.wall p false) (r.wall y false) := by
  have w := t.gap k l u
  have s := g.faceTogether (a:=false) (b:=false) f.within a (Nat.lt_trans u t.last)
    f.pulse (t.firstHit.page.trans q)
    ⟨fun b => w (.inl b.symm),fun h => w (.inr h)⟩ d
  rcases z with rfl|rfl
  · exact s.1
  exact s.2

theorem Visit.branchFixed (t : r.Visit p i j) (h : r.Visit p x y)
    (s : j<x ∨ y<i) (f : r.Branch p) (g : r.Good) (l : x<k) (u : k<y) :
    r.track i j k = r.track i j (k+1) := by
  have m := t.lt
  have a := t.last
  have b := h.last
  suffices r.track i j k - r.track i j (k+1) = 0 by omega
  rw [track_step,stretch_zero (p:=k) t.lt t.page]
  · split
    next q =>
      have c := t.firstHit.page.symm.trans h.firstHit.page
      have v1 := h.branchFace f g l u (by omega) (by omega) t.firstHit (.inr rfl)
      have v2 := h.branchFace f g l u (by omega) a t.lastHit (.inl rfl)
      exact g.shift_outer (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (t.color g) (v1.symm.trans v2)
    rfl
  intro z a1 b1 q
  apply g.shift_pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact g.along (by omega) (by omega) q (.inl (by omega))

theorem Visit.branchBalance (t : r.Visit p i j) (h : r.Visit p x y)
    (s : j<x ∨ y<i) (f : r.Branch p) (g : r.Good) :
    r.track i j (x+1) = r.track i j y := by
  suffices ∀ k, x<k → k≤y → r.track i j (x+1) = r.track i j k from
    this _ h.lt (Nat.le_refl _)
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro l u
    by_cases d : x=k
    · subst k;rfl
    exact (ih (by omega) (by omega)).trans (t.branchFixed h s f g (by omega) u)

theorem Visit.branchPlanar (t : r.Visit p i j) (h : r.Visit p x y)
    (s : j<x ∨ y<i) (f : r.Branch p) (g : r.Good) :
    Apart (r.wall (i+1) false) (r.wall j false) (r.wall (x+1) false) (r.wall y false) := by
  have m := t.lt
  have b := h.lt
  have l := t.last
  have v := h.last
  have q := t.branchBalance h s f g
  have q1 : r.track i j (x+1) - r.track i j y = 0 := by omega
  rw [track_step,stretch_zero (p:=i) t.lt t.page,if_pos rfl] at q1
  · exact g.shift_return (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (t.color g) q1
  intro k c a1 e
  apply g.shift_pair (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have z1 := t.branchFace f g c a1 e.symm (by omega) h.firstHit (.inr rfl)
  have z2 := t.branchFace f g c a1 e.symm v h.lastHit (.inl rfl)
  exact z1.symm.trans z2

theorem slot.branchUnique (b : r.slot p m i x) (d : r.slot p m i y)
    (t : r.Branch p) (g : r.Good) (a : limb p m)
    (l : i<r.len) (h : limb i x) (u : limb i y) : x=y := by
  rcases b with ⟨e,e1⟩|⟨f,f1⟩ <;> rcases d with ⟨w,w1⟩|⟨z,z1⟩
  · omega
  · exact (z.diff e).elim
  · exact (f.diff w).elim
  have v := g.two_limbs t.within l t.pulse f a
  rcases h with rfl|rfl <;> rcases u with rfl|rfl <;> first | rfl | exact (v ⟨f1,z1⟩).elim |
    exact (v ⟨z1,f1⟩).elim

theorem Passage.branchSeparate (h : r.Passage p m i j) (b : r.Passage p m x y)
    (t : r.Branch p) (g : r.Good) (a : limb p m) :
    i=x ∧ j=y ∨ j<x ∨ y<i := by
  have e := h.lt
  have f := b.lt
  have d : x≠j := by
    intro q;subst x
    have := b.left.branchUnique h.right t g a h.last (.inr rfl) (.inl rfl)
    omega
  have w : y≠i := by
    intro q;subst y
    have := h.left.branchUnique b.right t g a b.last (.inr rfl) (.inl rfl)
    omega
  have g1 : ¬(i<x ∧ x<j) := fun l => h.gap x l.1 l.2 b.firstHit
  have g2 : ¬(i<y ∧ y<j) := fun l => h.gap y l.1 l.2 b.lastHit
  have g3 : ¬(x<i ∧ i<y) := fun l => b.gap i l.1 l.2 h.firstHit
  have g4 : ¬(x<j ∧ j<y) := fun l => b.gap j l.1 l.2 h.lastHit
  omega

#print axioms Visit.branchPlanar
end Morgan.Bank.Road
