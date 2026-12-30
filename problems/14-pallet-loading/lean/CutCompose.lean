import CutWheel
import Blocks

/-! Closure of the exclusion under the two kinds of cuts. We reassemble
the actual child packings and add their losses. Degenerate wheels reduce
to guillotine cuts, including when only one child has positive area. -/

namespace PalletLoading.Cuts
open Grids Lines

variable {b W H U V L M n k : ℕ}

private theorem tiles (p : RealPacks W H 3 b n) :
    Cert W H 3 b n (n*(3*b)) := by
  obtain ⟨w,h,x,y,dir,fit,sep⟩ := real_iff_nat.mp p
  let z (i : Fin n) : Box := ⟨x i,y i,w i,h i⟩
  refine ⟨Fin n,inferInstance,z,by simp,?_,fit,sep,?_⟩
  · intro i
    dsimp only [z,Aligned]
    rcases dir i with ⟨a,c⟩|⟨a,c⟩
    · exact Or.inl ⟨dvd_of_eq a.symm,dvd_of_eq c.symm⟩
    · exact Or.inr ⟨dvd_of_eq a.symm,dvd_of_eq c.symm⟩
  · have size (i : Fin n) : (z i).w*(z i).h=3*b := by
      dsimp only [z]
      rcases dir i with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v,Nat.mul_comm]
    simp_rw [size]
    simp

/-- A leaf of capacity at most one cannot attain the forbidden count. -/
theorem base (s : Side b) (p : RealPacks W H 3 b n) (lo : n≤1) :
    ∃ L, Closed b W H n L := by
  have fit := Regions.upper p s.pos
  let d := W*H-n*(3*b)
  have a : W*H=n*(3*b)+d := by unfold d;omega
  refine ⟨d,p,a,?_⟩
  intro J w h _ _
  have := s.big
  have z := Nat.mul_le_mul_right (3*b) lo
  have ww : W<3 := by
    by_contra! bad
    have := Nat.mul_le_mul_right H bad
    omega
  have := no_tile s p ww
  rw [this,zero_mul,zero_add] at a
  have := Nat.le_mul_of_pos_left H (show 0<W by omega)
  omega

private theorem zero_width (a : Closed b 0 H n L) : L=0 := by
  have e := a.area
  rw [zero_mul] at e
  omega

private theorem zero_height (a : Closed b W 0 n L) : L=0 := by
  have e := a.area
  rw [mul_zero] at e
  omega

private theorem residue_w (s : Side b) {J : ℕ} (w : W=3*J*b+1) :
    W%b=1 ∧ W%3=1 := by
  have := s.big
  constructor
  · rw [w,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  · rw [w,mul_assoc]
    omega

private theorem residue_h {r : ℕ} (h : H=3*b+r) (low : r<b) : H%b=r := by
  rw [h,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt low]

/-- A vertical guillotine cut. The scores add, so each child with
positive loss must have width one modulo b. -/
theorem Closed.next (a : Closed b U H n L) (s : Side b) (c : Closed b V H k M) :
    Closed b (U+V) H (n+k) (L+M) := by
  have cert := (tiles a.pack).next (tiles c.pack)
  rw [← add_mul] at cert
  refine ⟨cert.sound (by decide) s.pos,by rw [add_mul,a.area,c.area];ring,?_⟩
  intro J w h rem low
  by_cases ux : U=0
  · subst U
    have := zero_width a
    exact c.excluded J (by omega) (by omega) (by omega) (by omega)
  by_cases vx : V=0
  · subst V
    have := zero_width c
    exact a.excluded J (by omega) (by omega) (by omega) (by omega)
  have big := s.big
  have wb := (residue_w s w).1
  have hb := residue_h h (by omega)
  have cost := score_next b (L+M) 0 0 U V H
  rw [board_score wb hb,zero_add,Nat.cast_add,mul_add] at cost
  have l := local_bound (r:=L+M) (by omega) (by omega)
    (bar_cost s a.pack a.area) 0 0
  have m := local_bound (r:=L+M) (by omega) (by omega)
    (bar_cost s c.pack c.area) U 0
  have := l.1
  have := m.1
  have left : Edge b U H L :=
    ⟨a.facts s (by omega) (by omega) (by omega) (by omega),l.2 (.inl rfl) (by omega)⟩
  have right : Edge b V H M :=
    ⟨c.facts s (by omega) (by omega) (by omega) (by omega),m.2 (.inr wb) (by omega)⟩
  exact vertical_false rem (by omega) h left right rfl

theorem Closed.above (a : Closed b W U n L) (s : Side b) (c : Closed b W V k M) :
    Closed b W (U+V) (n+k) (L+M) := by
  have cert := (tiles a.pack).above (tiles c.pack)
  rw [← add_mul] at cert
  refine ⟨cert.sound (by decide) s.pos,by rw [mul_add,a.area,c.area];ring,?_⟩
  intro J w h rem low
  by_cases uy : U=0
  · subst U
    have := zero_height a
    exact c.excluded J w (by omega) (by omega) (by omega)
  by_cases vy : V=0
  · subst V
    have := zero_height c
    exact a.excluded J w (by omega) (by omega) (by omega)
  have := s.big
  have wm := residue_w s w
  exact horizontal_false s rem wm.1 wm.2 h
    (a.facts s (by omega) (by omega) (by omega) (by omega))
    (c.facts s (by omega) (by omega) (by omega) (by omega)) rfl

variable {x m e t l h A B C D E a b' c d f : ℕ}

private def part (x y : ℕ) (p : RealPacks W H 3 b n) : Blocks.Part 3 b :=
  ⟨⟨x,y,W,H⟩,n,⟨_,tiles p⟩⟩

private theorem wheel_pack (s : Side b)
    (sw : RealPacks x (t+l) 3 b a) (nw : RealPacks (x+m) h 3 b b')
    (se : RealPacks (m+e) t 3 b c) (ne : RealPacks e (l+h) 3 b d)
    (mid : RealPacks m l 3 b f) :
    RealPacks (x+m+e) (t+l+h) 3 b (a+b'+c+d+f) := by
  let boxes := [part 0 0 sw,part 0 (t+l) nw,part x 0 se,part (x+m) t ne,part x t mid]
  have ok : Blocks.Valid (x+m+e) (t+l+h) boxes := by
    simp [Blocks.Valid,boxes,part,Within,Apart,List.pairwise_cons]
    all_goals omega
  obtain ⟨_,fit⟩ := Blocks.assemble boxes ok
  simpa [boxes,part,add_assoc] using fit.sound (by decide) s.pos

private theorem genuine (s : Side b)
    (sw : Closed b x (t+l) a A) (nw : Closed b (x+m) h b' B)
    (se : Closed b (m+e) t c C) (ne : Closed b e (l+h) d D)
    (mid : Closed b m l f E)
    (pos : 0<x ∧ 0<m ∧ 0<e ∧ 0<t ∧ 0<l ∧ 0<h) :
    Excluded b (x+m+e) (t+l+h) (A+B+C+D+E) := by
  intro J w high rem low
  have big := s.big
  let r := A+B+C+D+E
  have rb : r+2≤b := by unfold r;omega
  have rp : 0<r := by unfold r;omega
  have wm := residue_w s w
  have y := residue_h high (by omega)
  have q := score_wheel b r x m e t l h
  have hr : (t+l+h)%b=r := y
  rw [board_score wm.1 hr] at q
  have split : scale b r * r = scale b r * A + scale b r * B +
      scale b r * C + scale b r * D + scale b r * E := by
    unfold r
    simp only [Nat.cast_add,mul_add]
  rw [split] at q
  have p1 := local_bound rp rb (bar_cost s sw.pack sw.area) 0 0
  have p2 := local_bound rp rb (bar_cost s nw.pack nw.area) 0 (t+l)
  have p3 := local_bound rp rb (bar_cost s se.pack se.area) x 0
  have p4 := local_bound rp rb (bar_cost s ne.pack ne.area) (x+m) t
  have p5 := local_bound rp rb (bar_cost s mid.pack mid.area) x t
  have := p1.1
  have := p2.1
  have := p3.1
  have := p4.1
  have := p5.1
  have a1 := p1.2 (.inl rfl) (by omega)
  have a2 := p2.2 (.inl rfl) (by omega)
  have a3 := p3.2 (.inr (by rw [← add_assoc,wm.1])) (by omega)
  have a4 := p4.2 (.inr wm.1) (by omega)
  have data : Wheel b r x m e t l h A B C D E :=
    ⟨s,rb,rem,wm.1,wm.2,high,pos,rfl,
      ⟨sw.facts s (by omega) (by omega) (by omega) (by omega),a1⟩,
      ⟨nw.facts s (by omega) (by omega) (by omega) (by omega),a2⟩,
      ⟨se.facts s (by omega) (by omega) (by omega) (by omega),a3⟩,
      ⟨ne.facts s (by omega) (by omega) (by omega) (by omega),a4⟩,
      mid.facts s (by omega) (by omega) (by omega) (by omega)⟩
  exact data.impossible

/-- The general wheel permits all six boundary distances to vanish. -/
theorem Closed.wheel (s : Side b)
    (sw : Closed b x (t+l) a A) (nw : Closed b (x+m) h b' B)
    (se : Closed b (m+e) t c C) (ne : Closed b e (l+h) d D)
    (mid : Closed b m l f E) :
    Closed b (x+m+e) (t+l+h) (a+b'+c+d+f) (A+B+C+D+E) := by
  refine ⟨wheel_pack s sw.pack nw.pack se.pack ne.pack mid.pack,?_,?_⟩
  · linarith only [sw.area,nw.area,se.area,ne.area,mid.area]
  by_cases u : m=0
  · subst m
    have z := zero_width mid
    simp only [add_zero,zero_add] at nw se
    have v := se.above s ne
    rw [← add_assoc t l h] at v
    simpa only [z,add_zero,zero_add,add_assoc,add_comm,add_left_comm] using
      ((sw.above s nw).next s v).excluded
  by_cases v : l=0
  · subst l
    have z := zero_height mid
    simp only [add_zero,zero_add] at sw ne
    have u := sw.next s se
    rw [← add_assoc x m e] at u
    simpa only [z,add_zero,zero_add,add_assoc,add_comm,add_left_comm] using
      (u.above s (nw.next s ne)).excluded
  by_cases p : x=0
  · subst x
    have z := zero_width sw
    rw [zero_add] at nw
    simpa only [z,add_zero,zero_add,add_assoc,add_comm,add_left_comm] using
      (se.above s ((mid.above s nw).next s ne)).excluded
  by_cases q : e=0
  · subst e
    have z := zero_width ne
    rw [add_zero] at se
    simpa only [z,add_zero,zero_add,add_assoc,add_comm,add_left_comm] using
      ((sw.next s (se.above s mid)).above s nw).excluded
  by_cases r : t=0
  · subst t
    have z := zero_height se
    rw [zero_add] at sw
    simpa only [z,add_zero,zero_add,add_assoc,add_comm,add_left_comm] using
      (((sw.next s mid).above s nw).next s ne).excluded
  by_cases k : h=0
  · subst h
    have z := zero_height nw
    rw [add_zero] at ne
    simpa only [z,add_zero,zero_add,add_assoc,add_comm,add_left_comm] using
      (sw.next s (se.above s (mid.next s ne))).excluded
  exact genuine s sw nw se ne mid (by omega)

#print axioms Closed.next
#print axioms Closed.above
#print axioms Closed.wheel
end PalletLoading.Cuts
