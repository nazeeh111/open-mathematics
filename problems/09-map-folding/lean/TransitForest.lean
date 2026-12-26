import WindLimb

/-! Strict transits are ordered as a forest. Every strict descendant
is below exactly one immediate child. -/
namespace Morgan.Bank.Road

variable {r : Road} {i j k a b x y : Nat}

theorem Good.compare_arm (g : r.Good) (l : i<r.len) (m : k<r.len) (u : j<r.len)
    (s : r.straight i) (h : r.transit i j) (f : r.transit k j)
    (n : i≠k) (d : limb i a) (v : limb k b) (w : r.contains a b) :
    r.transit i k := by
  apply Classical.byContradiction
  intro t
  have q := g.uniform l m s (h.1.trans f.1.symm) ⟨Ne.symm n,t⟩ d
  have c : r.contains a k ∧ r.contains a (k+1) := by
    rcases v with rfl|rfl
    · exact ⟨w,q.mp w⟩
    exact ⟨q.mpr w,w⟩
  apply g.two_limbs l u s h d
  rcases f.2 with ⟨z,y⟩|⟨z,y⟩
  · exact ⟨c.1.trans z,c.2.trans y⟩
  exact ⟨c.2.trans y,c.1.trans z⟩

theorem Good.forest (g : r.Good) (l : i<r.len) (m : k<r.len) (u : j<r.len)
    (s : r.straight i) (t : r.straight k) (h : r.transit i j) (f : r.transit k j)
    (n : i≠k) : r.transit i k ∨ r.transit k i := by
  obtain ⟨a,d,v⟩ := h.covered (b:=j) (.inl rfl)
  obtain ⟨b,c,w⟩ := f.covered (b:=j) (.inl rfl)
  by_cases z : r.contains b a
  · exact .inr (g.compare_arm m l u t f h (Ne.symm n) c d z)
  have e := g.chain (d.bound l) (c.bound m) (Nat.le_of_lt u) v w
    (c.disjoint d (f.1.trans h.1.symm) (Ne.symm n)) z
  exact .inl (g.compare_arm l m u s h f n d c e)

theorem Good.first_branch (g : r.Good) (m : j<r.len) (h : r.transit i j) :
    ∃ k, k<r.len ∧ r.Direct i k ∧ r.touch k j := by
  have v := g.smaller_span m h
  generalize w : r.spanSize i-r.spanSize j = n
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    by_cases d : ∃ k, k<r.len ∧ r.transit i k ∧ r.transit k j
    · obtain ⟨k,u,e,f⟩ := d
      have q := g.smaller_span m f
      have z := g.smaller_span u e
      obtain ⟨x,b,y,t⟩ := ih (r.spanSize i-r.spanSize k) (by omega) u e z rfl
      refine ⟨_,b,y,.inr ?_⟩
      rcases t with rfl|t
      · exact f
      exact t.trans f
    exact ⟨_,m,⟨h,fun k u e f => d ⟨k,u,e,f⟩⟩,.inl rfl⟩

theorem Good.branch_unique (g : r.Good) (l : i<r.len) (s : r.straight i) (m : j<r.len)
    (u : x<r.len) (v : y<r.len) (a : r.Direct i x) (b : r.Direct i y)
    (c : r.touch x j) (d : r.touch y j) : x=y := by
  apply Classical.byContradiction
  intro e
  rcases c with rfl|c
  · rcases d with rfl|d
    · exact e rfl
    exact a.2 _ v b.1 d
  rcases d with rfl|d
  · exact b.2 _ u a.1 c
  rcases g.forest u v m (g.child l u s a.1.2) (g.child l v s b.1.2) c d e with f|f
  · exact b.2 _ u a.1 f
  exact a.2 _ v b.1 f

theorem Good.parent (g : r.Good) (l : i<r.len) (s : r.straight i)
    (h : r.transit i j) :
    ∃ k, k<r.len ∧ r.straight k ∧ r.Direct k j := by
  generalize w : r.spanSize i=n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases d : ∃ k, k<r.len ∧ r.transit i k ∧ r.transit k j
    · obtain ⟨k,u,e,f⟩ := d
      have q := g.smaller_span u e
      exact ih (r.spanSize k) (by omega) u (g.child l u s e.2) f rfl
    exact ⟨_,l,s,h,fun _ u e f => d ⟨_,u,e,f⟩⟩

end Morgan.Bank.Road
