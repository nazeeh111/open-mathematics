import OpenCap
import TrimTurns

/-! Deleting two cancelling corners in a bounded region. -/
namespace Morgan.DiskWords
open Sweep

variable {w x y z : Word} {s t : Int}

theorem Cap.peel (d : Cap x s) (e : Erase x w) : Cap w s := by
  induction d generalizing w with
  | leaf => exact e.single.elim
  | skip _ m ih =>
    obtain ⟨u,r,rfl⟩ := e.mark m
    exact .skip (ih r) m
  | @pass x b _ m ih =>
    rcases e.cons with q|q|⟨u,r,rfl⟩
    · omega
    · omega
    obtain ⟨z,h,rfl⟩ := r.mark m
    exact .pass (ih h) m
  | @split x y s a b ih jh =>
    rcases e.join with ⟨u,r,rfl⟩|⟨v,r,rfl⟩|⟨u,v,c,r,rfl⟩|⟨u,v,_,r,_⟩
    · exact .split (ih r) b
    · rcases r.start with h|⟨v,k,rfl⟩
      · simpa using Loose.fill a (b.frontC h)
      exact .split a (jh k)
    · simp at r; subst v
      exact (a.backC c).2.1 _ b
    · simp at r
  | @raise x y s a b ih jh =>
    rcases e.start with h|⟨v,r,rfl⟩
    · obtain ⟨u,l,rfl⟩ := peel_first h (by simpa using a.not_empty)
      have k : x = u.reverse++[2] := by simpa using congrArg List.reverse l
      simpa using (a.backC k).2.2 _ b
    rcases r.join with ⟨u,q,rfl⟩|⟨v,q,rfl⟩|⟨u,v,c,f,rfl⟩|⟨u,v,c,f,rfl⟩
    · simpa using Cap.raise (ih (show Erase x u.reverse by simpa using q.rev)) b
    · exact .raise a (jh q)
    · have k : x = 2::u.reverse := by simpa using congrArg List.reverse c
      obtain ⟨p,q,t,hp,hq,rfl⟩ := b.frontR f
      have g : Cap q (-(t+s)) := by rw [show -(t+s) = -s-t by omega]; exact hq
      simpa using Cap.raise (Loose.fill hp (a.frontC k)) g
    · have k : x = 3::u.reverse := by simpa using congrArg List.reverse c
      obtain ⟨p,q,t,hp,hq,l⟩ := a.frontR k
      have g : Cap (p++v) (-(s-t)) := by
        rw [show -(s-t)=t+ -s by omega]; exact Loose.fill hp (b.frontC f)
      have eq : u = q.reverse++p := by simpa using congrArg List.reverse l
      simpa [eq] using Cap.raise hq g
  | @lower x y s a b ih jh =>
    rcases e.stop with h|⟨v,r,rfl⟩
    · obtain ⟨u,l,rfl⟩ := peel_last h (by simpa using b.not_empty)
      have k : y = 2::u.reverse := by simpa using congrArg List.reverse l
      simpa using Loose.fill a (b.frontC k).rev
    rcases r.join with ⟨u,q,rfl⟩|⟨v,q,rfl⟩|⟨u,v,c,f,rfl⟩|⟨u,v,c,f,rfl⟩
    · exact .lower (ih q) b
    · simpa using Cap.lower a (jh (show Erase y v.reverse by simpa using q.rev))
    · have k : y = v.reverse++[3] := by simpa using congrArg List.reverse f
      obtain ⟨p,q,hp,hq,l⟩ := b.backR k
      have eq : v = q++p.reverse := by simpa using congrArg List.reverse l
      simpa [eq] using Cap.lower ((a.backC c).2.1 q hq) hp
    · have k : y = v.reverse++[2] := by simpa using congrArg List.reverse f
      obtain ⟨p,q,hp,hq,rfl⟩ := a.backR c
      simpa using Cap.lower hp ((b.backC k).2.1 q hq)

theorem Loose.peel (a : Loose x s) (h : Erase x w) : Loose w s :=
  (a.base.peel (.next h)).frontC rfl

theorem Floor.loose (a : Floor x) : ∃ s, Loose x s := by
  induction a with
  | nil => exact ⟨_,.nil⟩
  | mark _ h ih => obtain ⟨_,v⟩ := ih; exact ⟨_,.mark v h⟩
  | after _ h ih => obtain ⟨_,v⟩ := ih; exact ⟨_,.after v h⟩
  | before _ h ih => obtain ⟨_,v⟩ := ih; exact ⟨_,.before v h⟩

theorem Floor.peel (a : Floor x) (h : Erase x w) : Floor w := by
  obtain ⟨_,b⟩ := a.loose
  exact (b.peel h).floor

end Morgan.DiskWords
