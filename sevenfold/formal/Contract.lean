import Splice

namespace Nets
open Plan
variable {w : Word} {s x z a v0 d : Int} {n k l : Nat} {p r b t : Plan} {q : List Bool}

/-- Deleting an interval between the two passages of a surviving edge
    preserves all its interior tests and gives valid endpoint tests. -/
theorem Leg.across (h : Leg w s k p)
    (lo : s+k≤z) (hi : z+n≤s+k+p.width) (drop : p.width=r.width+n) :
    Leg (splice w z n) s k r := by
  obtain ⟨lk,hb,he,pa,ch,can⟩ := h
  refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
  · apply splice.both w n (by omega) (by omega)
    rw [show s+k+r.width+k+n=s+k+p.width+k by omega]; exact pa
  · apply splice.both w n (by omega) (by omega)
    rw [show s+k+r.width+n=s+k+p.width by omega]; exact ch
  · intro i u v
    rw [splice.before w n (by omega),splice.after w n (by omega),
        show s+k+r.width+k-i+n=s+k+p.width+k-i by omega]
    have := can i u v
    omega

theorem Pick.contract (h : Pick s p q x l b r) (v : Fits w s p) :
    Fits (splice w x (l+b.width+l)) s r := by
  induction h with
  | @first s k b t =>
    rw [Fits] at v
    have e := v.2.2.keepRight (k+b.width+k) (z:=s) (by omega)
    rwa [show s+k+b.width+k-↑(k+b.width+k)=s by omega] at e
  | @child s x k l p r b t q h ih =>
    rw [Fits] at v ⊢
    obtain ⟨lo,hi,drop,_,_⟩ := h.sizes
    refine ⟨v.1.across (z:=x) (n:=l+b.width+l) lo (by omega) drop,ih v.2.1,?_⟩
    have f := v.2.2.keepRight (l+b.width+l) (z:=x) (by omega)
    rwa [show s+k+p.width+k-↑(l+b.width+l)=s+k+r.width+k by omega] at f
  | @later s x k l p r b t q h ih =>
    rw [Fits] at v ⊢
    have lo := h.sizes.left
    have f : Fits w s (visit k p stop) := by
      rw [Fits]
      exact ⟨v.1,v.2.1,by simp [Fits]⟩
    have g := f.keepLeft (l+b.width+l) (z:=x) (by simp only [Plan.width]; omega)
    rw [Fits] at g
    exact ⟨g.1,g.2.1,ih v.2.2⟩

theorem Pick.guard (h : Pick s p q x l b r)
    (g : Guard w a v0 d (Placement.seg ⟨s,p⟩)) :
    Guard (splice w x (l+b.width+l)) a (v0-↑(l+b.width+l)) d (Placement.seg ⟨s,r⟩) := by
  obtain ⟨lo,hi,drop,_,_⟩ := h.sizes
  obtain ⟨ll,o,rr,lm,rm,ed,ext⟩ := g
  simp only [Placement.seg] at ll o rr lm rm ed ext
  constructor <;> simp only [Placement.seg]
  · exact ll
  · omega
  · omega
  · exact lm
  · omega
  · apply splice.both w (l+b.width+l) (by omega) (by omega)
    rwa [show s+r.width+↑(l+b.width+l)=s+p.width by omega]
  · intro i u v
    rw [splice.before w _ (by omega),splice.after w _ (by omega),
        show s+r.width+i+↑(l+b.width+l)=s+p.width+i by omega]
    have := ext i u v
    omega

end Nets
