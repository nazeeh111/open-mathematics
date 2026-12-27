import DiskCuts

/-! Closure of the vertical cut conditions under the interval operations. -/
namespace Morgan.Disk
variable {o : Outline} {c d e : Cut} {A B : List Cut}

structure Region (o : Outline) (c : Cut) (A : List Cut) : Prop where
  good : ∀ a ∈ A, Good o a
  span : ∀ a ∈ A, fits c.a c.b a
  nested : ∀ a ∈ A, ∀ b ∈ A, apart a b
  cover : ∀ x, c.a ≤ x → x ≤ c.b → ∃ a ∈ A, x = a.a ∨ x = a.b

theorem compose {l r : Nat} (a : fits l r c) (b : fits c.a c.b d) : fits l r d :=
  ⟨Nat.le_trans a.1 b.1,Nat.le_trans b.2 a.2⟩

theorem singleton (h : Good o c) (short : c.b = c.a + 1) : Region o c [c] := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [List.mem_singleton,forall_eq] using h
  · simp [fits]
  · simp [apart,fits]
  · exact fun x hx px => ⟨c,List.mem_cons_self,by omega⟩

theorem extend (h : Good o c) (a : Region o d A) (inner : fits c.a c.b d)
    (left : d.a ≤ c.a+1) (right : c.b ≤ d.b+1) : Region o c (c::A) := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact h
    · exact a.good _ m
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact compose inner (a.span _ m)
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl|m <;> rcases List.mem_cons.mp hy with rfl|n
    · exact .inr (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
    · exact .inr (.inr (.inl (compose inner (a.span _ n))))
    · exact .inr (.inr (.inr (compose inner (a.span _ m))))
    · exact a.nested _ m _ n
  · intro x l r
    by_cases e : x = c.a ∨ x = c.b
    · exact ⟨c,List.mem_cons_self,e⟩
    obtain ⟨y,hy,ey⟩ := a.cover x (by omega) (by omega)
    exact ⟨y,List.mem_cons_of_mem _ hy,ey⟩

structure Branch (c d e : Cut) : Prop where
  fitL : fits c.a c.b d
  fitR : fits c.a c.b e
  mid : d.b ≤ e.a
  noGap : e.a ≤ d.b + 1
  left : d.a ≤ c.a + 1
  right : c.b ≤ e.b + 1

theorem join (h : Good o c) (a : Region o d A) (b : Region o e B)
    (j : Branch c d e) : Region o c (c::(A++B)) := by
  have inc {x} (m : x ∈ A++B) : fits c.a c.b x := by
    rcases List.mem_append.mp m with p|q
    · exact compose j.fitL (a.span _ p)
    · exact compose j.fitR (b.span _ q)
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact h
    · exact (List.mem_append.mp m).elim (a.good x) (b.good x)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact inc m
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl|m <;> rcases List.mem_cons.mp hy with rfl|n
    · exact .inr (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
    · exact .inr (.inr (.inl (inc n)))
    · exact .inr (.inr (.inr (inc m)))
    rcases List.mem_append.mp m with k|k <;> rcases List.mem_append.mp n with t|t
    · exact a.nested _ k _ t
    · exact .inl (Nat.le_trans (a.span _ k).2 (Nat.le_trans j.mid (b.span _ t).1))
    · exact .inr (.inl (Nat.le_trans (a.span _ t).2 (Nat.le_trans j.mid (b.span _ k).1)))
    · exact b.nested _ k _ t
  · intro x l r
    by_cases m : x = c.a ∨ x = c.b
    · exact ⟨c,List.mem_cons_self,m⟩
    have := j.left
    have := j.right
    have := j.noGap
    by_cases k : x ≤ d.b
    · obtain ⟨y,hy,t⟩ := a.cover x (by omega) k
      exact ⟨y,List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hy)),t⟩
    obtain ⟨y,hy,t⟩ := b.cover x (by omega) (by omega)
    exact ⟨y,List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hy)),t⟩

theorem entire (h : Region o ⟨0,o.size⟩ A) : Mesh o A :=
  ⟨h.good,h.nested,fun x mx => h.cover x (Nat.zero_le _) mx⟩

end Morgan.Disk
