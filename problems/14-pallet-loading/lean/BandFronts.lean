import FrameRegions

/-! Packing between stepped fronts. The entries of a front are abscissas,
one per unit row, in order from the bottom. The type of a band is not
needed until specializing to a particular advance. -/
namespace PalletLoading.Fronts
open Grids Regions Lines Finset

abbrev Front := List ℕ
abbrev col (x h : ℕ) : Front := List.replicate h x

def atRow (u : Front) (i : ℕ) : ℕ := u[i]?.getD 0

def Between (u v : Front) (p : Box) : Prop :=
  0 < p.h ∧ p.y+p.h ≤ u.length ∧
  ∀ i, p.y ≤ i → i < p.y+p.h → atRow u i ≤ p.x ∧ p.x+p.w ≤ atRow v i

def Span (a b : ℕ) (u v : Front) (e : ℕ) : Prop :=
  u.length = v.length ∧ (∀ i, atRow u i ≤ atRow v i) ∧
  ∃ (I : Type) (_ : Fintype I) (g : I → Box),
    (∀ i, Aligned a b (g i)) ∧ (∀ i, Between u v (g i)) ∧
    (∀ i j, i ≠ j → Apart (g i) (g j)) ∧
    v.sum ≤ u.sum + (∑ i, (g i).w*(g i).h) + e

variable {a b e f H W x y h : ℕ} {u v s t : Front}

theorem at_col (r : ℕ) (hr : r<h) : atRow (col x h) r = x := by
  simp [atRow,col,List.getElem?_replicate,hr]

theorem sum_col (x h : ℕ) : (col x h).sum = x*h := by
  simp [col,List.sum_replicate,Nat.mul_comm]

theorem join_col (x r s : ℕ) : col x r ++ col x s = col x (r+s) := by
  exact (List.replicate_add ..).symm

theorem atLeft {i : ℕ} (hi : i < u.length) :
    atRow (u++v) i = atRow u i := by
  simp only [atRow,List.getElem?_append_left hi]

theorem atRight {i : ℕ} (hi : u.length ≤ i) :
    atRow (u++v) i = atRow v (i-u.length) := by
  simp only [atRow,List.getElem?_append_right hi]

theorem Span.same (u : Front) : Span a b u u 0 := by
  refine ⟨rfl,fun _ => le_rfl,Empty,inferInstance,Empty.elim,?_,?_,?_,?_⟩
  · intro i; exact i.elim
  · intro i; exact i.elim
  · intro i; exact i.elim
  · exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

private theorem separated {p q : Box} (hp : Between u v p) (hq : Between v s q) :
    Apart p q := by
  have ph := hp.1
  have qh := hq.1
  unfold Apart
  by_cases ov : p.y < q.y+q.h ∧ q.y < p.y+p.h
  · let i := max p.y q.y
    exact Or.inl (le_trans (hp.2.2 i (le_max_left ..) (by dsimp [i]; exact max_lt (by omega) ov.2)).2
      (hq.2.2 i (le_max_right ..) (by dsimp [i]; exact max_lt ov.1 (by omega))).1)
  · omega

theorem Span.next (m : Span a b u v e) (n : Span a b v s f) :
    Span a b u s (e+f) := by
  obtain ⟨l,d,I,it,g,ga,gg,gp,gc⟩ := m
  obtain ⟨r,k,J,jt,h,ha,hh,hp,hc⟩ := n
  refine ⟨l.trans r,fun i => le_trans (d i) (k i),I ⊕ J,inferInstance,Sum.elim g h,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact ga i
    · exact ha j
  · rintro (i|j)
    · obtain ⟨q,t,vv⟩ := gg i
      exact ⟨q,t,fun y z w => ⟨(vv y z w).1,le_trans (vv y z w).2 (k _)⟩⟩
    · obtain ⟨q,t,vv⟩ := hh j
      exact ⟨q,l.symm ▸ t,fun y z w => ⟨le_trans (d _) (vv y z w).1,(vv y z w).2⟩⟩
  · rintro (i|i) (j|j) ne
    · exact gp i j (fun e => ne (congrArg Sum.inl e))
    · exact separated (gg i) (hh j)
    · have z := separated (gg j) (hh i)
      simp only [Sum.elim_inr,Sum.elim_inl,Apart] at z ⊢
      omega
    · exact hp i j (fun e => ne (congrArg Sum.inr e))
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    omega

def up (k : ℕ) (p : Box) : Box := ⟨p.x,k+p.y,p.w,p.h⟩

theorem Span.above (m : Span a b u v e) (n : Span a b s t f) :
    Span a b (u++s) (v++t) (e+f) := by
  obtain ⟨l,d,I,it,g,ga,gg,gp,gc⟩ := m
  obtain ⟨r,k,J,jt,h,ha,hh,hp,hc⟩ := n
  refine ⟨by simp [l,r],?_,I ⊕ J,inferInstance,Sum.elim g (fun i => up u.length (h i)),?_,?_,?_,?_⟩
  · intro i
    by_cases z : i<u.length
    · rw [atLeft z,atLeft (by omega : i<v.length)]
      exact d _
    · rw [atRight (by omega : u.length≤i),atRight (by omega : v.length≤i),l]
      exact k _
  · rintro (i|j)
    · exact ga i
    · exact ha j
  · rintro (i|j)
    · obtain ⟨q,bd,hv⟩ := gg i
      simp only [Between,Sum.elim_inl,List.length_append]
      refine ⟨q,by omega,?_⟩
      intro x hx hy
      rw [atLeft (by omega : x<u.length),atLeft (by omega : x<v.length)]
      exact hv _ hx hy
    · obtain ⟨q,bd,hv⟩ := hh j
      simp only [Between,Sum.elim_inr,List.length_append,up]
      refine ⟨q,by omega,?_⟩
      intro x hx hy
      rw [atRight (by omega : u.length ≤ x),atRight (by omega : v.length ≤ x),← l]
      exact hv _ (by omega) (by omega)
  · rintro (i|i) (j|j) ne
    · exact gp i j (fun e => ne (congrArg Sum.inl e))
    · exact Or.inr (Or.inr (Or.inl (le_trans (gg i).2.1 (Nat.le_add_right _ _))))
    · exact Or.inr (Or.inr (Or.inr (le_trans (gg j).2.1 (Nat.le_add_right _ _))))
    · have z := hp i j (fun e => ne (congrArg Sum.inr e))
      simp only [Sum.elim_inr,up,Apart] at z ⊢
      omega
  · rw [Fintype.sum_sum_type]
    simp only [List.sum_append,Sum.elim_inl,Sum.elim_inr,up]
    omega

theorem Span.sound (s : Span a b (col 0 H) (col W H) e) : Build W H a b e := by
  obtain ⟨_,_,I,it,g,ga,gg,gp,gc⟩ := s
  refine ⟨Fintype.card I,I,it,g,le_rfl,ga,?_,gp,?_⟩
  · intro i
    obtain ⟨h,t,p⟩ := gg i
    simp only [col,List.length_replicate] at t
    have z := (p (g i).y le_rfl (by omega)).2
    rw [at_col _ (by omega : (g i).y<H)] at z
    exact ⟨z,t⟩
  · rw [sum_col,sum_col,zero_mul,zero_add] at gc
    exact Nat.sub_le_iff_le_add.mpr gc

private theorem mono_col (h : ℕ) (le : x≤y) (i : ℕ) :
    atRow (col x h) i ≤ atRow (col y h) i := by
  by_cases t : i<h
  · rw [at_col _ t,at_col _ t]
    exact le
  · simp [atRow,col,List.getElem?_replicate,t]

theorem Span.rect {w : ℕ} (dim : (a ∣ w ∧ b ∣ h) ∨ (b ∣ w ∧ a ∣ h))
    (xy : x+w=y) : Span a b (col x h) (col y h) 0 := by
  by_cases ht : h=0
  · simpa [col,ht] using Span.same (a:=a) (b:=b) []
  refine ⟨by simp [col],mono_col _ (by omega),Unit,inferInstance,
    fun _ => ⟨x,0,w,h⟩,fun _ => dim,?_,fun i j ne => (ne (Subsingleton.elim i j)).elim,?_⟩
  · intro i
    refine ⟨by simpa using Nat.pos_of_ne_zero ht,by simp [col],?_⟩
    intro j _ hj
    simp only [zero_add] at hj
    rw [at_col _ hj,at_col _ hj]
    exact ⟨le_rfl,le_of_eq xy⟩
  · simp [← xy]
    rw [mul_add,mul_comm h w]

theorem Span.hole (h : ℕ) (le : x≤y) :
    Span a b (col x h) (col y h) ((y-x)*h) := by
  refine ⟨by simp [col],mono_col _ le,Empty,inferInstance,Empty.elim,?_,?_,?_,?_⟩
  · intro i; exact i.elim
  · intro i; exact i.elim
  · intro i; exact i.elim
  · simp
    rw [mul_comm (y-x),← mul_add,Nat.add_sub_of_le le]

theorem Span.stack (z : Span a b u v 0) (k : Span a b s t 0) :
    Span a b (u++s) (v++t) 0 := z.above k

theorem Span.concat (z : Span a b u v 0) (k : Span a b v s e) :
    Span a b u s e := by simpa using z.next k

theorem Span.finish (z : Span a b u v e) (k : Span a b v s 0) :
    Span a b u s e := by simpa using z.next k

theorem Span.wide (bh : a ∣ h) (le : x≤y) (ph : x ≡ y [MOD b]) :
    Span a b (col x h) (col y h) 0 :=
  Span.rect (w:=y-x) (Or.inr ⟨(Nat.modEq_iff_dvd' le).mp ph,bh⟩) (Nat.add_sub_of_le le)

theorem Span.tall (bh : b ∣ h) (le : x≤y) (ph : x ≡ y [MOD a]) :
    Span a b (col x h) (col y h) 0 :=
  Span.rect (w:=y-x) (Or.inl ⟨(Nat.modEq_iff_dvd' le).mp ph,bh⟩) (Nat.add_sub_of_le le)

theorem Span.free (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (hp : a*b ∣ h) (l : x+a*b ≤ y) : Span a b (col x h) (col y h) 0 := by
  let val := Nat.chineseRemainder cop (y-x) 0
  let z := val.val
  have z₁ : z ≡ y-x [MOD a] := val.property.1
  have z₂ : z ≡ 0 [MOD b] := val.property.2
  have bd : z<a*b := by
    exact Nat.chineseRemainder_lt_mul cop (y-x) 0 ha.ne' hb.ne'
  have ze : b ∣ z := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using z₂)
  have eq : x+z ≤ y := by omega
  have he : x+z ≡ y [MOD a] := by
    simpa only [Nat.add_sub_of_le (show x≤y by omega)] using z₁.add_left x
  exact (Span.rect (w:=z) (y:=x+z)
    (Or.inr ⟨ze,dvd_trans (dvd_mul_right a b) hp⟩) rfl).concat
    (Span.tall (dvd_trans (dvd_mul_left b a) hp) eq he)

#print axioms Span.free
#print axioms Span.next
#print axioms Span.above
#print axioms Span.rect
#print axioms Span.hole
#print axioms Span.sound
end PalletLoading.Fronts
