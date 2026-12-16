import Three
import BinaryInput
import VectorFactor

/-! The alternative for an energy-3d vector in the disjoint-row
congruence. The input is a binary aperiodic pair. -/
namespace ShortSpectra
open GolayDivision GolayShort GolayDual Finset
set_option maxHeartbeats 6000000
set_option Elab.async false
noncomputable section

lemma tot_rev (x : R) : total (rev x)=total x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single i a =>
    change total (rev (atom i a))=total (atom i a)
    rw [flip_atom,total_at,total_at]

lemma tot_prod (x y : R) : total (x*y)=total x*total y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul,map_add,map_add,ha,hb,add_mul]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [mul_add,map_add,map_add,hu,hv,mul_add]
    | single j b =>
      change total (atom i a * atom j b)=total (atom i a)*total (atom j b)
      rw [AddMonoidAlgebra.single_mul_single]
      exact (total_at (i+j) (a*b)).trans (by rw [total_at,total_at])

lemma sq4 (a : ℤ) : a*a%4=0 ∨ a*a%4=1 := by
  have h : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3:=by omega
  rw [Int.mul_emod]
  rcases h with h|h|h|h <;> rw [h] <;> decide

variable {a b x C E : R} {d : ℕ}

lemma tot_mod (hd : d%4=1) (norm : gram a b=(d:R)*x) : total x%4≠3 := by
  have h:=congrArg total norm
  change total (a*rev a+b*rev b)=total ((d:R)*x) at h
  rw [map_add,tot_prod,tot_prod,tot_rev,tot_rev,←nsmul_eq_mul,map_nsmul,nsmul_eq_mul] at h
  have w : (d:ℤ)%4=1:=by omega
  have j:=congrArg (fun t : ℤ=> t%4) h
  change (_+_)%4=((d:ℤ)*total x)%4 at j
  rw [Int.add_emod,Int.mul_emod (d:ℤ),w,one_mul,Int.emod_emod] at j
  rcases sq4 (total a) with h1|h1 <;> rcases sq4 (total b) with h2|h2 <;>
    rw [h1,h2] at j <;> omega

lemma has_pos (r : represented x) (m : x 0=3) (h : total x%4≠3)
    (z : ∀ i : ℤ, 0<i → x i=0) : False := by
  have e : x=atom 0 3 := by
    ext i
    rw [atom_at]
    rcases lt_trichotomy i 0 with t|t|t
    · rw [←flip r,z _ (by omega),if_neg (by omega)]
    · subst i;rw [m,if_pos rfl]
    · rw [z i t,if_neg (by omega)]
  rw [e,total_at] at h
  exact h (by decide)

lemma midpoint_sign {k l : ℤ} (r : represented x) (m : x 0=3) (h : total x%4≠3)
    (p : peak x k) (w : midpoint x k l) : x l=2 ∨ x l= -2 := by
  obtain ⟨hl,kl,hk,nz,lower,upper,zero⟩:=w
  let y:=atom 0 3+atom k 1+atom (-k) 1+atom l (x l)+atom (-l) (x l)
  have eq : x=y := by
    ext i
    change x i=atom 0 3 i+atom k 1 i+atom (-k) 1 i+atom l (x l) i+atom (-l) (x l) i
    by_cases a : i=0
    · subst i; simp [atom_at,m,show k≠0 by omega,show l≠0 by omega]
    by_cases b : i=k
    · subst i; simp only [atom_at,if_pos rfl,hk];split_ifs <;> omega
    by_cases c : i= -k
    · subst i; rw [flip r];simp only [atom_at,if_pos rfl,hk];split_ifs <;> omega
    by_cases e : i=l
    · subst i;simp only [atom_at,if_pos rfl];split_ifs <;> omega
    by_cases f : i= -l
    · subst i;rw [flip r];simp only [atom_at,if_pos rfl];split_ifs <;> omega
    have v (j : ℤ) (hj : 0<j) (u : j≠l) (t : j≠k) : x j=0 := by
      rcases lt_or_gt_of_ne t with ht|ht
      · exact zero j hj ht u
      · exact p.2.2 j ht
    have zi : x i=0 := by
      rcases lt_or_gt_of_ne a with t|t
      · rw [←flip r];exact v _ (by omega) (by omega) (by omega)
      · exact v _ t e b
    rw [zi];simp only [atom_at];split_ifs <;> omega
  rw [eq] at h
  unfold y at h
  simp only [map_add,total_at] at h
  omega

lemma mid_short {k l : ℤ} (p : peak x k) (w : midpoint x k l)
    (norm : gram a b=(d:R)*x) (q : congr d C E a b) (e : mass a b=3*(d:ℤ))
    (sg : x l=2 ∨ x l= -2) : ∃ u v, congr d C E u v ∧ mass u v=(d:ℤ) := by
  obtain ⟨hl,kl,hk,_⟩:=w
  obtain ⟨s,hs,sl⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ s*x l= -2 := by
    rcases sg with h|h
    · exact ⟨-1,Or.inr rfl,by rw [h];decide⟩
    · exact ⟨1,Or.inl rfl,by rw [h];decide⟩
  let f:=bin l s
  let A:=f*a
  let B':=f*b
  have prod (i : ℤ) : gram A B' i =
      2*gram a b i+s*(gram a b (i-l)+gram a b (i+l)) := by
    rw [←bin_norm l s hs,show gram A B'=f*rev f*gram a b by exact scale a b f]
  have mass' : mass A B'=2*(d:ℤ) := by
    rw [←gram_zero,prod,zero_sub,zero_add,gram_flip,gram_zero,e,norm,scalar]
    calc
      _ = 6*(d:ℤ)+2*d*(s*x l) := by ring
      _ = _ := by rw [sl];ring
  have top (i : ℤ) (hi : 3*l<i) : gram A B' i=0 := by
    rw [prod,norm,scalar,scalar,scalar,p.2.2 i (by omega),p.2.2 (i-l) (by omega),
        p.2.2 (i+l) (by omega)]
    ring
  have last : gram A B' (3*l)=s*d := by
    rw [prod,norm,scalar,scalar,scalar,p.2.2 (3*l) (by omega),
      p.2.2 (3*l+l) (by omega),show 3*l-l=k by omega,hk]
    ring
  have low : mass A B'≤ 2*(s*gram A B' (3*l)) := by
    rw [mass',last]
    rcases hs with h|h <;> rw [h] <;> linarith
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩:=zero_fold (by omega : 0<3*l) hs top low
  have t:=quotient_mass (by omega : 0<3*l) hs top hu hv
  refine ⟨u,v,?_,by omega⟩
  apply cancel_head (bin_starter (by omega : 0<3*l) s)
  rw [show bin (3*l) s*(C*v-E*u)=f*(C*b-E*a) by
    rw [show f*(C*b-E*a)=C*B'-E*A by unfold A B';ring,hv,hu];ring]
  exact dvd_mul_of_dvd_right q _

def limited (x : R) : Prop := ∃ k : ℤ, peak x k ∧
  ((∀ i : ℤ, 0<i → i<k → x i=0) ∨ ∃ l : ℤ, triangle x k l) ∧
  ∃ p : Period, p.k=k ∧ p.s=x k ∧ avg p x=1

theorem disjoint (hd : d%4=1) (bound : (d:R) ∣ gram a b)
    (q : congr d C E a b) (e : mass a b=3*(d:ℤ)) :
    (∃ u v, congr d C E u v ∧ mass u v=(d:ℤ)) ∨
    ∃ x : R, gram a b=(d:R)*x ∧ limited x := by
  obtain ⟨x,hx⟩:=bound
  have hd' : 0<d:=by omega
  have r : represented x:=⟨d,a,b,hd',hx.symm⟩
  have m : x 0=3 := by
    apply mul_left_cancel₀ (by omega : (d:ℤ)≠0)
    rw [←scalar,←hx,gram_zero,e,mul_comm]
  have h:=tot_mod hd hx
  rcases classify r m with z|⟨k,p,z⟩
  · exact (has_pos r m h z).elim
  have fold : ∃ t : Period, t.k=k ∧ t.s=x k ∧ avg t x=1 := by
    let t : Period:=⟨k,x k,p.1,p.2.1⟩
    refine ⟨t,rfl,rfl,?_⟩
    rw [high_mass t r m (fun i hi => p.2.2 i (by change 2*k≤i at hi; have:=p.1;omega))]
    change 3-2*x k*x k=1
    rcases p.2.1 with h'|h' <;> rw [h'] <;> decide
  rcases z with single|⟨l,w|w⟩
  · exact Or.inr ⟨x,hx,k,p,Or.inl single,fold⟩
  · exact Or.inl (mid_short p w hx q e (midpoint_sign r m h p w))
  · exact Or.inr ⟨x,hx,k,p,Or.inr ⟨l,w⟩,fold⟩

theorem original_rows {n e : ℕ} (len : n=2*d*e) (hd : d%4=1) (he : 0<e)
    {u v : Golay.Row} (hu : Golay.binary n u) (hv : Golay.binary n v)
    (hc : Golay.complementary n u v) (first : C+E=word n u) (second : C-E=word n v)
    (q : congr d C E a b) (en : mass a b=3*(d:ℤ)) :
    (∃ f g, congr d C E f g ∧ mass f g=(d:ℤ)) ∨
    ∃ x : R, gram a b=(d:R)*x ∧ limited x := by
  obtain ⟨s,G,_,ep⟩:=original len (by omega) he hu hv hc
  have p : C=G.C := by
    apply scalar_cancel (by decide : 0<(2:ℕ))
    have j:=first.trans ep.first.symm
    have l:=second.trans ep.second.symm
    rw [Nat.cast_ofNat]
    calc
      _ = C+E+(C-E) := by ring
      _ = _ := by rw [j,l];ring
  have t : E=G.E := by
    rw [p] at first
    exact add_left_cancel (first.trans ep.first.symm)
  rw [p,t] at q ⊢
  exact disjoint hd (G.scope q) q en

#print axioms original_rows
end
end ShortSpectra
