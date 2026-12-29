import HoleInterior

/-! Four Chinese remainder candidates suffice for an unspecified
hole. Zero remainders jointly give the first positive period. -/

namespace PalletLoading.Hole

variable {a b W H x y r s t : ℕ}

def least (cop : a.Coprime b) (r s : ℕ) :=
  let d := (Nat.chineseRemainder cop r s).val
  if d=0 then a*b else d

def candidates (cop : a.Coprime b) :=
  [least cop 0 0,least cop 0 (b-1),least cop (a-1) 0,least cop (a-1) (b-1)]

private theorem least_spec (cop : a.Coprime b) (hx : 0<x) (hr : x%a=r) (hs : x%b=s)
    (ra : r<a) (sb : s<b) :
    0<least cop r s ∧ least cop r s≤x ∧ least cop r s%a=r ∧ least cop r s%b=s := by
  let d := Nat.chineseRemainder cop r s
  have h : x ≡ d.val [MOD a*b] := Nat.chineseRemainder_modEq_unique cop
    (show x%a=r%a by rw [hr,Nat.mod_eq_of_lt ra])
    (show x%b=s%b by rw [hs,Nat.mod_eq_of_lt sb])
  have small : d.val<a*b := Nat.chineseRemainder_lt_mul cop r s (by omega) (by omega)
  have eq : x%(a*b)=d.val := (show x%(a*b)=d.val%(a*b) from h).trans (Nat.mod_eq_of_lt small)
  have ex : d.val%a=r := (show d.val%a=r%a from d.property.1).trans (Nat.mod_eq_of_lt ra)
  have ey : d.val%b=s := (show d.val%b=s%b from d.property.2).trans (Nat.mod_eq_of_lt sb)
  change (0<(if d.val=0 then a*b else d.val)) ∧ (if d.val=0 then a*b else d.val)≤x ∧
    (if d.val=0 then a*b else d.val)%a=r ∧ (if d.val=0 then a*b else d.val)%b=s
  split
  · rename_i zero
    have div : a*b∣x := Nat.dvd_of_mod_eq_zero (eq.trans zero)
    have pos : 0<a*b := Nat.mul_pos (by omega) (by omega)
    refine ⟨pos,Nat.le_of_dvd hx div,?_,?_⟩
    · rw [Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)]
      simpa only [zero,Nat.zero_mod] using ex
    · rw [Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)]
      simpa only [zero,Nat.zero_mod] using ey
  · have bound := Nat.mod_le x (a*b)
    exact ⟨by omega,by omega,ex,ey⟩

theorem Position.diagonal (p : Position W H a b x y) (ha : 1<a) (hb : 1<b)
    (cop : a.Coprime b) : ∃ t∈candidates cop, Position W H a b t t := by
  obtain ⟨l,r,d,u,f,g⟩ := p
  let za := x%a
  let zb := x%b
  let t := least cop za zb
  have la : za<a := Nat.mod_lt x (by omega)
  have lb : zb<b := Nat.mod_lt x (by omega)
  have sa : y%a=za := by unfold za; unfold Sign at f; omega
  have sb : y%b=zb := by unfold zb; unfold Sign at g; omega
  have mx : 0<t ∧ t≤x ∧ t%a=za ∧ t%b=zb := least_spec cop l rfl rfl la lb
  have my : t≤y := (least_spec cop d sa sb la lb).2.1
  refine ⟨t,?_,mx.1,by omega,mx.1,by omega,?_,?_⟩
  · have ar : za=0 ∨ za=a-1 := by unfold za; unfold Sign at f; omega
    have br : zb=0 ∨ zb=b-1 := by unfold zb; unfold Sign at g; omega
    unfold t candidates
    rcases ar with e|e <;> rcases br with j|j <;> simp [e,j]
  · unfold Sign at f ⊢
    unfold za at mx sa
    omega
  · unfold Sign at g ⊢
    unfold zb at mx sb
    omega

def seek (W H a b : ℕ) : List ℕ → Option ℕ
  | [] => none
  | z::zs => if Position W H a b z z then some z else seek W H a b zs

def site (W H a b : ℕ) : Option ℕ :=
  if cop : a.Coprime b then seek W H a b (candidates cop) else none

private theorem found {l : List ℕ} (h : seek W H a b l=some t) : Position W H a b t t := by
  induction l with
  | nil => contradiction
  | cons z zs ih =>
    rw [seek] at h
    split at h
    · exact (Option.some.inj h) ▸ (by assumption : Position W H a b z z)
    · exact ih h

private theorem exists_site {l : List ℕ} (h : t∈l) (g : Position W H a b t t) :
    ∃ z, seek W H a b l=some z := by
  induction l with
  | nil => contradiction
  | cons z zs ih =>
    rw [seek]
    split
    · exact ⟨z,rfl⟩
    · rename_i bad
      exact ih ((List.mem_cons.mp h).resolve_left (fun eq => bad (eq ▸ g)))

theorem site_sound (h : site W H a b=some t) :
    a.Coprime b ∧ Position W H a b t t := by
  unfold site at h
  split at h
  · exact ⟨by assumption,found h⟩
  · contradiction

theorem site_complete (ha : 1<a) (hb : 1<b) (cop : a.Coprime b)
    (p : Position W H a b x y) : ∃ t, site W H a b=some t := by
  rw [site,dif_pos cop]
  obtain ⟨t,mem,valid⟩ := p.diagonal ha hb cop
  exact exists_site mem valid

#print axioms Position.diagonal
#print axioms site_sound
#print axioms site_complete
end PalletLoading.Hole
