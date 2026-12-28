import PulseWork

namespace Morgan.DiskWords

variable {x y z u v : List Pulse} {a b : Pulse}

theorem Weave.before (h : Weave [] x) (t : Weave u y) : Weave u (x++y) := h.app t

theorem Weave.after (h : Weave u x) (t : Weave [] y) : Weave u (x++y) := by
  simpa using h.app t

theorem Weave.first (h : Weave u x) (e : u=a::v) :
    ∃ l r, x = l++a::r ∧ Weave [] l ∧ Weave v r := by
  induction h generalizing v with
  | nil => contradiction
  | bare m =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨[],[],rfl,.nil,.nil⟩
  | clasp _ _ => contradiction
  | @app l r s t p q ih jh =>
    cases l with
    | nil =>
      obtain ⟨A,B,f,g,h⟩ := jh e
      exact ⟨r++A,B,by simp [f],p.before g,h⟩
    | cons b l =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      obtain ⟨A,B,f,g,h⟩ := ih rfl
      exact ⟨A,B++t,by simp [f],g,h.app q⟩

theorem Weave.small (h : Weave u v) (f : a ∈ u) : a.mark < 2 := by
  induction h with
  | nil => contradiction
  | bare m => simpa [List.mem_singleton.mp f] using m
  | app _ _ ih jh => exact (List.mem_append.mp f).elim ih jh
  | clasp _ _ => contradiction

theorem Weave.cut (h : Weave (u++v) x) :
    ∃ y z, x=y++z ∧ Weave u y ∧ Weave v z := by
  induction u generalizing x with
  | nil => exact ⟨[],x,rfl,.nil,h⟩
  | cons a u ih =>
    obtain ⟨A,B,e,g,b⟩ := h.first rfl
    obtain ⟨y,z,r,m,n⟩ := ih b
    exact ⟨A++a::y,z,by simp [e,r],g.before ((Weave.bare (a:=a) (h.small (by simp))).app m),n⟩

theorem Weave.last (h : Weave [a] x) :
    ∃ l r, x=l++a::r ∧ Weave [] l ∧ Weave [] r :=
  h.first rfl

theorem Weave.trans (h : Weave u v) (g : Weave v x) : Weave u x := by
  induction h generalizing x with
  | nil => exact g
  | bare => exact g
  | app _ _ ih jh =>
    obtain ⟨l,r,rfl,s,t⟩ := g.cut
    exact (ih s).app (jh t)
  | @clasp a b m t _ ih =>
    obtain ⟨l,r,rfl,p,q⟩ := g.first rfl
    obtain ⟨z,w,rfl,f,k⟩ := q.cut
    obtain ⟨y,u,rfl,d,e⟩ := k.last
    have B := (Weave.clasp t ((ih f).before d)).after e
    simpa using p.before B

end Morgan.DiskWords
