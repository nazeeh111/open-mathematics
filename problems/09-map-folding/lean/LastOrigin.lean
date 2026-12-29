import FirstCut

/-! In a shortest failing path, descend to the last nonleaf with a zero projected arm. Its children are all positive, and each lies between the same leaves. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y h : Nat}

/-- A nonleaf with one arm at the origin of the projected walk. -/
structure AtOrigin (r : Road) (p : Nat) : Prop extends r.Branch p where
  below : ∃ k, k<r.len ∧ r.transit p k
  zero : ∃ x, limb p x ∧ r.ClearCentral x

/-- There are no further nonleaves at the origin below this one. -/
structure LastOrigin (r : Road) (p : Nat) : Prop extends r.AtOrigin p where
  last : ∀ k, r.transit p k → ¬r.AtOrigin k

theorem AtOrigin.deeper (z : r.AtOrigin p) (c : r.Core) :
    ∃ k, r.touch p k ∧ r.LastOrigin k := by
  generalize e : r.spanSize p = n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases a : ∃ k, r.transit p k ∧ r.AtOrigin k
    · obtain ⟨k,l,w⟩ := a
      have := c.good.smaller_span w.within l
      obtain ⟨j,g,t⟩ := ih _ (by omega : r.spanSize k<n) w rfl
      refine ⟨_,.inr ?_,t⟩
      rcases g with rfl|g
      · exact l
      exact l.trans g
    exact ⟨p,.inl rfl,z,fun j d y => a ⟨j,d,y⟩⟩

theorem AtOrigin.no_twig (z : r.AtOrigin p) (d : r.Residual) : ¬r.Twig p := by
  intro t
  obtain ⟨x,u,v⟩ := z.zero
  obtain ⟨i,j,_,_,w,_,e⟩ := d.both_pressures t
  obtain ⟨k,l,h,a,b,g⟩ := e x u
  exact g (v k ⟨⟨Nat.lt_trans h w.last,a⟩,b,i,j,
    t.leaves i (Nat.lt_trans w.lt w.last) w.into,t.leaves j w.last w.out,l,h⟩)

theorem LastOrigin.next (z : r.LastOrigin p) (c : r.Core)
    (l : k<r.len) (s : r.Direct p k) (f : ¬r.Tip k) : r.Central k := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x,b,u⟩ := z.zero
  obtain ⟨y,w,e⟩ := (s.paired c z.toBranch l no).1 _ b
  have a : r.Branch k := ⟨l,c.good.child z.within l z.pulse s.1.2⟩
  apply z.last _ s.1
  refine ⟨a,?_,y,w,fun h t => (e h t).symm.trans (u h t)⟩
  apply Classical.byContradiction
  exact fun none => f ⟨l,a.pulse,fun j m v => none ⟨j,m,v⟩⟩

theorem LastOrigin.child (z : r.LastOrigin p) (d : r.Residual) :
    ∃ k, r.Direct p k ∧ r.Central k := by
  suffices ∃ k, k<r.len ∧ r.Direct p k ∧ ¬r.Tip k by
    obtain ⟨k,l,s,f⟩ := this
    exact ⟨k,s,z.next d.toCore l s f⟩
  apply Classical.byContradiction
  intro no
  apply z.no_twig d
  refine ⟨z.within,z.pulse,z.below,?_⟩
  intro h l v
  obtain ⟨k,b,s,g⟩ := d.good.first_branch l v
  have t : r.Tip k := Classical.byContradiction fun x => no ⟨k,b,s,x⟩
  rcases g with rfl|g
  · exact t
  exact (t.none _ l g).elim

theorem LastOrigin.between (z : r.LastOrigin p) (d : r.Residual) :
    r.dir p=false ∧ ∃ i j, r.Tip i ∧ r.Tip j ∧ i<p ∧ p<j := by
  obtain ⟨k,a,b⟩ := z.child d
  obtain ⟨i,j,s,t,l,u⟩ := b.between
  obtain ⟨v,w,e⟩ := d.toCore.inner_positive s t l u b.pos z.within z.pulse a
  exact ⟨v,i,j,s,t,w,e⟩

theorem LastOrigin.children (z : r.LastOrigin p) (d : r.Residual)
    (b : k<r.len) (v : r.Direct p k) : r.Central k := by
  obtain ⟨f,i,j,s,t,l,u⟩ := z.between d
  obtain ⟨q,a,e⟩ := d.toCore.inner_child s t l u z.pulse f b v
  exact ⟨⟨b,d.good.child z.within b z.pulse v.1.2⟩,q,i,j,s,t,a,e⟩

theorem Residual.last_origin (d : r.Residual) : ∃ p, r.LastOrigin p := by
  obtain ⟨p,i,j,v⟩ := d.first_cut
  obtain ⟨x,b,g⟩ := (v.first.paired d.toCore v.step.toBranch
    (Nat.lt_of_le_of_lt v.order.1 v.step.within)).2 i (.inl rfl)
  have h : r.AtOrigin p :=
    ⟨v.step.toBranch,v.step.has_child d.toCore,x,b,fun k t =>
      (g k t).trans ((v.clear d.toCore).1 k t)⟩
  obtain ⟨q,_,a⟩ := h.deeper d.toCore
  exact ⟨q,a⟩

#print axioms LastOrigin.children
#print axioms Residual.last_origin
end Morgan.Bank.Road
