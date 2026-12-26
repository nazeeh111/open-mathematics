import CoreSlope

/-! Negative--negative pairs can be forgotten. The smaller set of
obligations is necessary and sufficient on each core. -/

namespace Morgan.DiskWords
open Sweep

variable {x y : List Pulse}

theorem Weave.supports (w : Weave x y) (s : OddList x) : Supports y := by
  induction w with
  | nil => exact .nil
  | bare m => exact .free s.first.1 m
  | app _ _ ih jh =>
    exact .app (ih fun _ h => s _ (List.mem_append_left _ h))
      (jh fun _ h => s _ (List.mem_append_right _ h))
  | @clasp a b m t p ih =>
    have f := ih (fun _ h => by simp at h)
    rcases t with ⟨ha,hb,⟨v,e⟩|⟨u,_,v⟩⟩
    · exact .bind ha e v p.energy_eq.symm f
    have z : pos b.h=false := by
      rcases v with v|v
      · rwa [v]
      rw [v,show a.h+2=a.h+1+1 by omega,pos_inc,pos_inc,Bool.not_not,u]
    exact Supports.app (.free u ha) (.app f (.free z hb))

end Morgan.DiskWords

namespace Morgan.Bank.Road
open Sweep DiskWords
variable {r : Road}

theorem Paper.support (p : r.Paper) : Supports (marks (r.base 0) r.word) := by
  obtain ⟨x,h,w⟩ := p
  exact w.supports (by
    intro a m
    obtain ⟨f,y⟩ := h a m
    exact ⟨by rw [f]; decide,y⟩)

theorem Core.support_iff (c : r.Core) :
    r.Paper ↔ Supports (marks (r.base 0) r.word) :=
  ⟨Paper.support,c.of_support⟩

theorem Core.sufficient (f : ∀ r : Road, r.Core → ActiveBefore r.len →
    Supports (marks (r.base 0) r.word)) : PeakPaths :=
  peak_of_core (fun r c _ _ a => c.of_support (f r c a))

#print axioms Core.support_iff
end Morgan.Bank.Road
