import SliceWalls

/-! Place a slice just before the first target or just after the last.
All moving gates have a common page and the same chamber there. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}

variable {M P : SetN} {K n o u v : Nat} {w' : Order} {r z' : Bool}

theorem Block.safe (m : q.Block P M) (f : q.Slice x s P)
    (a : ∀ i, P i → ∀ r t, (q.w (q.out i) r<K ↔ q.w (q.out i) r<q.w (q.h i) t))
    (b : ∀ i, P i → ∀ k l, Edge q.n (x%2) k l → ¬M k → ¬M l →
      ∀ r t, slot (q.w k r) (q.w l r) K ↔ mid (q.w k r) (q.w l r) (q.w (q.out i) t)) :
    Safe q.n q.w M K := by
  constructor
  · intro p i j k e d v l u r t
    obtain ⟨y,h,z⟩ := m.cross e d v
    have w := a _ y r t
    rw [z,h] at w
    have c : ¬q.B j := fun g => v (m.stay e d g)
    have z := q.band.outside e.left l e.right (m.inside d) (m.inside u) c t t r
    have u1 := q.ok.ne (s:=t) (t:=r) e.left e.right (.inl e.diff)
    have u2 := q.ok.ne (s:=t) (t:=r) l e.right (.inl fun o => v (o ▸ u))
    unfold mid at z
    omega
  intro p i j k l e d v g u t r b'
  obtain ⟨y,_,z⟩ := m.cross e d v
  have j1 := (f.strict y).page.trans e.page.symm
  rw [← j1] at g
  have w := b _ y _ _ g u t r b'
  rwa [z] at w

def TargetSlot (q : Zone) (P : SetN) (K : Nat) :=
  ∃ i, P i ∧ (K=low q.w (q.out i) ∨ K=high q.w (q.out i)+1)

theorem TargetSlot.touch (h : q.TargetSlot P K) :
    ∃ i, P i ∧ ∃ t, K=q.w (q.out i) t ∨ K=q.w (q.out i) t+1 := by
  obtain ⟨i,a,g⟩ := h
  refine ⟨i,a,?_⟩
  unfold low high at g
  by_cases v : q.w (q.out i) false < q.w (q.out i) true
  · rcases g with g|g
    · exact ⟨false,.inl (by omega)⟩
    exact ⟨true,.inr (by omega)⟩
  rcases g with g|g
  · exact ⟨true,.inl (by omega)⟩
  exact ⟨false,.inr (by omega)⟩

theorem TargetSlot.chamber (h : q.TargetSlot P K) (m : q.Block P M) (f : q.Slice x s P)
    (a : P i) (d : Edge q.n (x%2) k l) (u : ¬M k) (v : ¬M l) (r t : Bool) :
    slot (q.w k r) (q.w l r) K ↔ mid (q.w k r) (q.w l r) (q.w (q.out i) t) := by
  obtain ⟨j,b,z,w⟩ := h.touch
  have g := d
  rw [(f.strict b).page] at g
  have c := m.no_touch b g u v
  exact (slot.ref (q.ok.ne d.left (m.gate b).edge.right (.inl c.1))
    (q.ok.ne d.right (m.gate b).edge.right (.inl c.2)) w).trans (m.targets f b a d u v z t r)

theorem RaySlot (m : q.Block P M) (f : q.Slice x s P)
    (z : sep q.w (q.h x) (q.out x)) :
    ∃ K, q.TargetSlot P K ∧ Safe q.n q.w M K := by
  rcases z with z|z
  · obtain ⟨i,a,g⟩ := minBy (P:=P) (fun i => low q.w (q.out i)) f.exists1
    have w : q.TargetSlot P (low q.w (q.out i)) := ⟨i,a,.inl rfl⟩
    refine ⟨_,w,m.safe f ?_ (fun _ b _ _ => fun d => w.chamber m f b d)⟩
    intro j b r t
    have u := (f.strict b).ins
    have v := (f.strict b).outer (.inl z)
    have p : low q.w (q.out i)≤low q.w (q.out j) := g j b
    have := wall_bounds q.w (q.out j) r
    have := wall_bounds q.w (q.h j) t
    unfold below at z;unfold encl at u v;omega
  obtain ⟨n,bd⟩ := boundN (high q.w) q.n
  obtain ⟨i,a,g⟩ := maxBy (P:=P) (n:=n) (fun i => high q.w (q.out i))
    (fun j b => Nat.le_of_lt (bd _ (m.gate b).edge.right)) f.exists1
  have w : q.TargetSlot P (high q.w (q.out i)+1) := ⟨i,a,.inr rfl⟩
  refine ⟨_,w,m.safe f ?_ (fun _ b _ _ => fun d => w.chamber m f b d)⟩
  intro j b r t
  have u := (f.strict b).ins
  have v := (f.strict b).outer (.inr z)
  have p : high q.w (q.out j)≤high q.w (q.out i) := g j b
  have := wall_bounds q.w (q.out j) r
  have := wall_bounds q.w (q.h j) t
  unfold below at z;unfold encl at u v;omega

#print axioms RaySlot

end Zone
end

end Ribbon
