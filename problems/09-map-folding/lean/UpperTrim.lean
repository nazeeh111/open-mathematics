import CapTrim

namespace Morgan.DiskWords
open Sweep

variable {w x y z : Word} {s : Int}

theorem Upper.endsC (a : Upper x) (h : x = w++[2]) :
    ∃ p q t, Upper p ∧ Loose q t ∧ w=p++3::q.reverse := by
  cases a with
  | nil => simp at h
  | mark _ m => have := (last_eq h).2; omega
  | after => have := (last_eq h).2; contradiction
  | @before v z s u c =>
    rw [show v++3::z.reverse = (v++[3])++z.reverse by simp] at h
    obtain ⟨q,l,rfl⟩ := peel_last h (by simpa using c.not_empty)
    have t := c.frontC (w:=q.reverse) (by simpa using congrArg List.reverse l)
    exact ⟨v,_,_,u,t,by simp⟩

theorem Upper.endsR (a : Upper x) (h : x = w++[3]) :
    ∃ p q t, Upper p ∧ Cap q t ∧ w=p++q := by
  cases a with
  | nil => simp at h
  | mark _ m => have := (last_eq h).2; omega
  | after u c => exact ⟨_,_,_,u,c,(last_eq h).1.symm⟩
  | @before v z s u c =>
    rw [show v++3::z.reverse = (v++[3])++z.reverse by simp] at h
    obtain ⟨q,l,rfl⟩ := peel_last h (by simpa using c.not_empty)
    obtain ⟨p,r,t,hp,hr,eq⟩ := c.frontR (w:=q.reverse) (by simpa using congrArg List.reverse l)
    have l' : q = r.reverse++p := by simpa using congrArg List.reverse eq
    exact ⟨_,p,t,.before u hr,hp,by simp [l']⟩

theorem Upper.peel (u : Upper x) (e : Erase x w) : Upper w := by
  induction u generalizing w with
  | nil => exact e.not_nil.elim
  | mark _ m ih =>
    obtain ⟨a,k,rfl⟩ := e.mark m
    exact .mark (ih k) m
  | @after v x s u c ih =>
    rcases e.stop with h|⟨t,l,rfl⟩
    · obtain ⟨p,q,rfl⟩ := peel_last h c.not_empty
      exact u.join (c.backC q).1
    rcases l.join with ⟨a,b,rfl⟩|⟨a,b,rfl⟩|⟨a,b,j,k,rfl⟩|⟨a,b,j,k,rfl⟩
    · exact .after (ih b) c
    · exact .after u (c.peel b)
    · obtain ⟨p,q,_,g,f,rfl⟩ := u.endsC j
      obtain ⟨r,t,_,d,m,rfl⟩ := c.frontR k
      simpa using Upper.after (Upper.before g (Loose.fill d f)) m
    obtain ⟨p,q,_,g,f,rfl⟩ := u.endsR j
    simpa using Upper.after g (Loose.fill f (c.frontC k))
  | @before v x s u c ih =>
    rcases e.join with ⟨a,b,rfl⟩|⟨a,b,rfl⟩|⟨a,b,j,k,rfl⟩|⟨a,b,_,k,_⟩
    · exact .before (ih b) c
    · rcases b.start with l|⟨r,g,rfl⟩
      · have y : x = a.reverse++[2] := by simpa using congrArg List.reverse l
        simpa using u.join (c.backC y).1.rev
      simpa using Upper.before u (c.peel (show Erase x r.reverse by simpa using g.rev))
    · simp at k
      subst b
      obtain ⟨p,q,_,g,f,rfl⟩ := u.endsC j
      simpa using Upper.before g (Loose.fill c f)
    · simp at k

end Morgan.DiskWords
