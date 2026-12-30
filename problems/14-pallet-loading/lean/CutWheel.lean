import CutData
import CutWeights

/-! Local impossibility of an area-tight cut. The parameters x,m,e are
the successive horizontal distances between cuts. The corresponding
vertical distances are t,l,h. Thus m by l is the central rectangle.
The five losses A,B,C,D,E refer to SW,NW,SE,NE and center in that order. -/

namespace PalletLoading.Cuts

variable {b r U V L W H K : ℕ}

private theorem One.tall (o : One b U V L) (small : L<b) (hi : 3*b≤V) :
    V%3≠2 := by
  have := o.levels
  exact o.high (by omega)

private theorem One.mid (o : One b U V L) (small : L<b) (lo : b≤V) (hi : V<3*b) :
    U%3≠1 := by
  have := o.levels
  exact o.middle (by omega)

private theorem One.first_two (o : One b U V L) (wide : 1<U) (two : V%3=2) :
    2*b≤V := by
  have := o.levels
  have a : V≠L := fun e => by have := o.low e wide; omega
  have c : V≠b+L := fun e => by have := o.first e; omega
  omega

private theorem Edge.short_wide (p : Edge b U V L) (wide : 1<U) (lt : V<b) :
    V%3=0 := by
  rcases p.border with h|h
  · exact p.short lt h
  · have o := p.one h
    have := o.levels
    exact o.low (by omega) wide

private theorem Edge.full_height (p : Edge b U H L) (le : L<b)
    (hi : 3*b≤H) (two : H%3=2) : L=0 := by
  rcases p.border with h|h
  · exact h
  · exact absurd two ((p.one h).tall le hi)

theorem vertical_false (hr : r%3=2) (small : r<b) (tall : H=3*b+r)
    (left : Edge b U H L) (right : Edge b W H K) (sum : L+K=r) : False := by
  have a := left.full_height (by omega) (by omega) (by omega)
  have c := right.full_height (by omega) (by omega) (by omega)
  omega

theorem horizontal_false (s : Side b) (hr : r%3=2) (w : W%b=1) (m : W%3=1)
    (tall : U+V=3*b+r) (bottom : Child b W U L) (top : Child b W V K)
    (sum : L+K=r) : False := by
  have hb := s.big
  have a := bottom.one w
  have c := top.one w
  have va : U=L ∨ U=3*b+L := by
    have := a.levels
    have e : ¬(U=b+L ∨ U=2*b+L) := fun q => a.middle q m
    omega
  have vc : V=K ∨ V=3*b+K := by
    have := c.levels
    have e : ¬(V=b+K ∨ V=2*b+K) := fun q => c.middle q m
    omega
  rcases va with u|u
  · have hi : V=3*b+K := by omega
    have := a.low u (c.wide (by omega))
    exact c.high hi (by omega)
  · have lo : V=K := by omega
    have := c.low lo (a.wide (by omega))
    exact a.high u (by omega)

/-- The four boundary children have the edge condition. The central
child need only satisfy the general interior conditions. -/
structure Wheel (b r x m e t l h A B C D E : ℕ) : Prop where
  side : Side b
  small : r+2≤b
  rem : r%3=2
  wb : (x+m+e)%b=1
  w3 : (x+m+e)%3=1
  tall : t+l+h=3*b+r
  pos : 0<x ∧ 0<m ∧ 0<e ∧ 0<t ∧ 0<l ∧ 0<h
  loss : A+B+C+D+E=r
  sw : Edge b x (t+l) A
  nw : Edge b (x+m) h B
  se : Edge b (m+e) t C
  ne : Edge b e (l+h) D
  center : Child b m l E

namespace Wheel
variable {x m e t l h A B C D E : ℕ}

private theorem rotate (z : Wheel b r x m e t l h A B C D E) :
    Wheel b r e m x h l t D C B A E := by
  have := z.pos
  have := z.loss
  have := z.tall
  refine ⟨z.side,z.small,z.rem,?_,?_,by omega,by omega,by omega,?_,?_,?_,?_,z.center⟩
  · rw [show e+m+x=x+m+e by omega,z.wb]
  · rw [show e+m+x=x+m+e by omega,z.w3]
  · rw [add_comm h l]
    exact z.ne
  · rw [add_comm e m]
    exact z.se
  · rw [add_comm m x]
    exact z.nw
  · rw [add_comm l t]
    exact z.sw

/-- At either end of the bottom pair, the width has residue zero or one. -/
private theorem left_width (z : Wheel b r x m e t l h A B C D E) :
    x%b=0 ∨ x%b=1 := by
  have sm := z.small
  have hr := z.rem
  have pos := z.pos
  have ht := z.tall
  have hb := z.side.residue
  have w := z.w3
  by_contra! no
  have other : (m+e)%b≠0 ∧ (m+e)%b≠1 := by
    have q := residues z.side.pos x (m+e)
    rw [← add_assoc,z.wb] at q
    have := Nat.mod_lt x z.side.pos
    omega
  have fa := z.sw.border.resolve_right no.2
  have fc := z.se.border.resolve_right other.2
  have levels := (z.sw.period fa).resolve_left no.1
  have low := (z.se.period fc).resolve_left other.1
  have u := z.sw.perfect fa
  have v := z.se.perfect fc
  have cap : t+l=3*b := by omega
  have := z.nw.short_wide (by omega) (by omega)
  omega

private theorem complement (z : Wheel b r x m e t l h A B C D E) :
    x%b+(m+e)%b=1 := by
  have q := residues z.side.pos x (m+e)
  rw [← add_assoc,z.wb] at q
  have := z.left_width
  have := Nat.mod_lt (m+e) z.side.pos
  omega

private theorem other (z : Wheel b r x m e t l h A B C D E) :
    e%b+(x+m)%b=1 := by
  rw [add_comm x m]
  exact z.rotate.complement

/-- If the two left widths are multiples of b, the two right losses
already exhaust the entire vacancy budget. -/
private theorem equal (z : Wheel b r x m e t l h A B C D E)
    (zero : x%b=0) (one : e%b=1) : False := by
  have wx := z.complement
  have wu := z.other
  have sm := z.small
  have hr := z.rem
  have pos := z.pos
  have ht := z.tall
  have w := z.w3
  have ym : (x+m)%b=0 := by omega
  have mm : m%b=0 := by
    rw [Nat.add_mod,zero,zero_add,Nat.mod_mod] at ym
    exact ym
  have a := z.sw.multiple zero
  have b0 := z.nw.multiple ym
  have g := z.center.multiple mm
  have loss := z.loss
  have c := z.se.one (by omega)
  have d := z.ne.one one
  by_cases low : t<b
  · have order := c.levels
    have f := z.se.short_wide (by omega) low
    exact d.tall (by omega) (by omega) (by omega)
  by_cases high : l+h<b
  · have order := d.levels
    have f := z.nw.short (by omega) b0
    have k := z.center.short (by omega) g
    exact c.tall (by omega) (by omega) (by omega)
  have cm := c.mid (by omega) (by omega) (by omega)
  have dm := d.mid (by omega) (by omega) (by omega)
  have p := z.sw.perfect a
  have q := z.nw.perfect b0
  omega

/-- The two narrower odd corners are southeast and northwest. -/
private theorem narrow (z : Wheel b r x m e t l h A B C D E)
    (zero : x%b=0) (endzero : e%b=0) : False := by
  have wx := z.complement
  have wu := z.other
  have sm := z.small
  have hr := z.rem
  have pos := z.pos
  have ht := z.tall
  have w := z.w3
  have loss := z.loss
  have ym : (x+m)%b=1 := by omega
  have mm : m%b=1 := by
    rw [Nat.add_mod,zero,zero_add,Nat.mod_mod] at ym
    exact ym
  have a := z.sw.multiple zero
  have f := z.ne.multiple endzero
  have c := z.se.one (by omega)
  have p := z.nw.one ym
  have tc : t<3*b := by
    by_contra! hi
    have := z.ne.short (by omega) f
    exact c.tall (by omega) hi (by omega)
  have hu : h<3*b := by
    by_contra! hi
    have := z.sw.short (by omega) a
    exact p.tall (by omega) hi (by omega)
  have force_h (lo : b≤t) : 2*b≤h := by
    have := c.mid (by omega) lo tc
    have := z.sw.perfect a
    exact p.first_two (by omega) (by omega)
  have force_t (lo : b≤h) : 2*b≤t := by
    have := p.mid (by omega) lo hu
    have := z.ne.perfect f
    exact c.first_two (by omega) (by omega)
  have lt : t<b := by
    by_contra! hi
    have := force_h hi
    have := force_t (by omega)
    omega
  have lh : h<b := by
    by_contra! hi
    have := force_t hi
    omega
  have tm := z.se.short_wide (by omega) lt
  have hm := z.nw.short_wide (by omega) lh
  have e1 := c.levels
  have e2 := p.levels
  exact (z.center.one mm).tall (by omega) (by omega) (by omega)

/-- The two wider odd corners are southwest and northeast. The short
central rectangle would lose at least b-1 cells in a single row. -/
private theorem wide (z : Wheel b r x m e t l h A B C D E)
    (one : x%b=1) (endone : e%b=1) : False := by
  have wx := z.complement
  have wu := z.other
  have sm := z.small
  have hr := z.rem
  have pos := z.pos
  have ht := z.tall
  have w := z.w3
  have loss := z.loss
  have ym : (x+m)%b=0 := by omega
  have mm : m%b=b-1 := by
    have := residues z.side.pos x m
    omega
  have c := z.se.multiple (by omega)
  have p := z.nw.multiple ym
  have a := z.sw.one one
  have f := z.ne.one endone
  have ta : t+l<3*b := by
    by_contra! hi
    have := z.nw.short (by omega) p
    exact a.tall (by omega) hi (by omega)
  have hf : l+h<3*b := by
    by_contra! hi
    have := z.se.short (by omega) c
    exact f.tall (by omega) hi (by omega)
  have eq : t+l=2*b+A ∧ l+h=2*b+D := by
    have := a.levels
    have := f.levels
    omega
  have am := a.middle (Or.inr eq.1)
  have fm := f.middle (Or.inr eq.2)
  have pc := z.se.perfect c
  have pp := z.nw.perfect p
  have hb := z.side.residue
  have zero : t%3=0 ∧ h%3=0 := by omega
  have mods : A%3=0 ∧ D%3=0 := by omega
  have thin := z.center.thin (by omega)
  omega

theorem impossible (z : Wheel b r x m e t l h A B C D E) : False := by
  rcases z.left_width with low|low <;> rcases z.rotate.left_width with high|high
  · exact z.narrow low high
  · exact z.equal low high
  · exact z.rotate.equal high low
  · exact z.wide low high

end Wheel
#print axioms vertical_false
#print axioms horizontal_false
#print axioms Wheel.impossible
end PalletLoading.Cuts
