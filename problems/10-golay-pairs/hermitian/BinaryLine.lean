import Orbit
import LaurentEnds
import Mathlib.Data.ZMod.Basic

/-! Reduction modulo two, the reciprocal line condition and its
small-weight obstruction. The length of the rows is arbitrary. -/
namespace GolayNeighbour
open GolayDivision GolayShort Finset
open scoped Pointwise
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

scoped instance : NoZeroDivisors (ZMod 2) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    exact (by decide : ∀ a b : ZMod 2, a*b=0 → a=0 ∨ b=0)

scoped instance : IsDomain (ZMod 2) := NoZeroDivisors.to_isDomain _

abbrev B := AddMonoidAlgebra (ZMod 2) ℤ

def down (f : R) : B :=
  Finsupp.mapRange (fun a : ℤ => (a : ZMod 2)) (Int.cast_zero) f

@[simp] lemma down_at (f : R) (i : ℤ) : down f i = (f i : ZMod 2) := by
  simp [down]

def red : R →+* B where
  toFun := down
  map_zero' := by ext i; simp
  map_one' := by
    ext i
    simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_apply]
  map_add' x y := by
    ext i
    rw [down_at,Finsupp.add_apply,Finsupp.add_apply,down_at,down_at,Int.cast_add]
  map_mul' x y := by
    ext i
    rw [down_at, mulCoeff, GolaySkew.left_coeff, Finsupp.sum, Finsupp.sum,
      Int.cast_sum]
    symm
    simp only [Int.cast_mul]
    have small : (down x).support ⊆ x.support := by
      intro j hj
      simp only [Finsupp.mem_support_iff, down_at] at hj ⊢
      intro z; simp [z] at hj
    simp only [down_at]
    refine sum_subset small ?_
    intro j _ h
    have t := Finsupp.not_mem_support_iff.mp h
    rw [down_at] at t
    rw [t,zero_mul]

@[simp] lemma red_at (f : R) (i : ℤ) : red f i = (f i : ZMod 2) := down_at _ _

def flip : B →+* B :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (-AddMonoidHom.id ℤ)

@[simp] theorem flip_apply (a : B) (i : ℤ) : flip a i = a (-i) := by
  have h := Finsupp.mapDomain_apply (f := fun j : ℤ => -j) neg_injective a (-i)
  simpa [flip,AddMonoidAlgebra.mapDomainRingHom] using h

@[simp] lemma flip_twice (a : B) : flip (flip a) = a := by ext i; simp

@[simp] lemma red_rev (x : R) : red (rev x) = flip (red x) := by ext i; simp

def z (i : ℤ) : B := AddMonoidAlgebra.single i 1

@[simp] lemma z_mul (i j : ℤ) : z i * z j = z (i+j) := by
  simp [z,AddMonoidAlgebra.single_mul_single]

@[simp] lemma z_zero : z 0 = 1 := rfl

@[simp] lemma z_ne (i : ℤ) : z i ≠ 0 := by simp [z]

@[simp] lemma flip_z (i : ℤ) : flip (z i) = z (-i) := by
  ext j
  rw [flip_apply]
  simp [z,AddMonoidAlgebra.single_apply,neg_eq_iff_eq_neg]

lemma z_apply (i j : ℤ) : z i j = if i = j then 1 else 0 := by
  simp [z,Finsupp.single_apply]

@[simp] lemma red_atom (i : ℤ) : red (atom i 1) = z i := by
  ext j
  simp [atom_at,z_apply]

lemma z_cancel (i : ℤ) (x : B) : z (-i) * (z i * x) = x := by
  rw [← mul_assoc,z_mul,neg_add_cancel,z_zero,one_mul]


lemma red_zero (x : R) : red x = 0 ↔ (2:R) ∣ x := by
  rw [show (2:R) = ((2:ℕ):R) by rfl,dvd_iff]
  constructor
  · intro h i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 2).mp
    rw [← red_at,h]; rfl
  · intro h
    ext i
    exact (red_at x i).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 2).mpr (h i))

lemma red_card (x : R) : ((red x).support.card:ℤ) ≤ energy x := by
  have a : (red x).support ⊆ x.support := Finsupp.support_mapRange (hf := Int.cast_zero)
  have b := card_le_card a
  have c := card_energy x
  omega

lemma bit (a : ZMod 2) (ha : a≠0) : a=1 := by
  exact (by decide : ∀ v : ZMod 2, v≠0 → v=1) a ha

lemma red_lift (a : B) : ∃ x, red x = a := by
  let x : R := Finsupp.mapRange (fun u : ZMod 2 => (u.val:ℤ)) (by decide) a
  refine ⟨x,?_⟩
  ext i
  rw [red_at]
  simp [x]

lemma z_one {a : B} (h : a.support.card = 1) : ∃ i, a=z i := by
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  refine ⟨i,?_⟩
  ext j
  rw [z_apply]
  split
  · next e =>
    exact bit _ (Finsupp.mem_support_iff.mp (by simp [hi,e]))
  · next e =>
    exact Finsupp.not_mem_support_iff.mp (by rw [hi,mem_singleton]; exact Ne.symm e)

lemma z_two {a : B} (h : a.support.card = 2) :
    ∃ i j, i<j ∧ a=z i+z j := by
  obtain ⟨i,j,ne,hi⟩ := card_eq_two.mp h
  have u : a=z i+z j := by
    ext k
    rw [Finsupp.add_apply,z_apply,z_apply]
    by_cases e : i=k
    · subst k
      rw [if_pos rfl,if_neg (Ne.symm ne),add_zero]
      exact bit _ (Finsupp.mem_support_iff.mp (by simp [hi]))
    by_cases d : j=k
    · subst k
      rw [if_neg e,if_pos rfl,zero_add]
      exact bit _ (Finsupp.mem_support_iff.mp (by simp [hi]))
    rw [if_neg e,if_neg d,zero_add]
    exact Finsupp.not_mem_support_iff.mp (by simp [hi,Ne.symm e,Ne.symm d])
  rcases lt_or_gt_of_ne ne with e|e
  · exact ⟨i,j,e,u⟩
  · exact ⟨j,i,e,u.trans (add_comm _ _)⟩

lemma z_unit {a : B} (h : a * flip a = 1) : ∃ i, a = z i := by
  obtain ⟨i,s,ax,ne⟩ := GolaySkew.unit_site (isUnit_of_mul_eq_one a (flip a) h)
  exact ⟨i,by rw [ax,bit _ ne];rfl⟩

lemma add_at (a b : B) (i : ℤ) : (a+b) i = a i + b i := rfl

lemma gap_eq {i j k l : ℤ} (ij : i<j) (kl : k<l)
    (m : (z i + z j)*flip (z i + z j) = (z k + z l)*flip (z k + z l)) :
    j-i=l-k := by
  simp only [map_add,flip_z,add_mul,mul_add,z_mul] at m
  have u:=congrArg (fun a : B => a (j-i)) m
  dsimp only at u
  by_contra ne
  have zl : i + -i ≠ j-i := by omega
  have zr : j + -j ≠ j-i := by omega
  have za : k + -k ≠ j-i := by omega
  have zb : l + -l ≠ j-i := by omega
  have ze : i + -j ≠ j-i := by omega
  have zf : k + -l ≠ j-i := by omega
  have zg : l + -k ≠ j-i := by omega
  simp only [add_at,z_apply,if_neg zl,if_neg zr,if_neg za,
    if_neg zb,if_neg ze,if_neg zf,if_neg zg,if_pos (show j + -i = j-i by omega),
    zero_add,add_zero] at u
  exact one_ne_zero u

lemma low_words {a b : B} (ha : a≠0) (hb : b≠0)
    (h : a*flip a=b*flip b) (w : a.support.card + b.support.card ≤ 4) :
    ∃ i, b=z i*a := by
  have both {p q : B} (p1 : p.support.card=1)
      (n : p*flip p=q*flip q) : ∃ i j, p=z i ∧ q=z j := by
    obtain ⟨i,hi⟩:=z_one p1
    have eq : q*flip q = 1 := by rw [←n,hi,flip_z,z_mul,add_neg_cancel,z_zero]
    obtain ⟨j,hj⟩:=z_unit eq
    exact ⟨i,j,hi,hj⟩
  have shift {i j : ℤ} (s : a=z i) (t : b=z j) : ∃ r, b=z r*a :=
    ⟨j-i,by rw [s,t,z_mul,sub_add_cancel]⟩
  by_cases a1 : a.support.card=1
  · obtain ⟨_,_,s,t⟩:=both a1 h
    exact shift s t
  by_cases b1 : b.support.card=1
  · obtain ⟨_,_,t,s⟩:=both b1 h.symm
    exact shift s t
  have pa : 0<a.support.card:=card_pos.mpr (Finsupp.support_nonempty_iff.mpr ha)
  have pb : 0<b.support.card:=card_pos.mpr (Finsupp.support_nonempty_iff.mpr hb)
  obtain ⟨i,j,ij,s⟩ := z_two (show a.support.card=2 by omega)
  obtain ⟨k,l,kl,t⟩ := z_two (show b.support.card=2 by omega)
  rw [s,t] at h
  have e:=gap_eq ij kl h
  exact ⟨k-i,by rw [s,t,mul_add,z_mul,z_mul,sub_add_cancel,
    show k-i+j=l by omega]⟩

structure Line where
  x : B
  y : B
  hx : x ≠ 0
  hy : y ≠ 0
  eq : x*flip x = y*flip y

namespace Line

def code (L : Line) (a b : B) := L.x*b=L.y*a

def lat (L : Line) (a b : R) := L.code (red a) (red b)

def basic (L : Line) := ∃ k, L.y=z k*L.x

variable {L : Line} {a b : B}

lemma words_iso (h : L.code a b) : a*flip a=b*flip b := by
  have t := congrArg flip h
  change flip (L.x*b) = flip (L.y*a) at t
  rw [map_mul,map_mul] at t
  have nn : flip L.y ≠ 0 := by
    intro e
    exact L.hy (by rw [← flip_twice L.y,e,map_zero])
  apply mul_left_cancel₀ (mul_ne_zero L.hy nn)
  change L.x*b=L.y*a at h
  calc
    _ = (L.y*a)*(flip L.y*flip a) := by ring
    _ = (L.x*b)*(flip L.x*flip b) := by rw [h,t]
    _ = (L.x*flip L.x)*(b*flip b) := by ring
    _ = _ := by rw [L.eq]

theorem obstruction (non : ¬L.basic) (h : L.code a b)
    (w : a.support.card + b.support.card ≤ 4) : a=0 ∧ b=0 := by
  have eq:=words_iso h
  unfold code at h
  by_cases az : a=0
  · rw [az,mul_zero] at h
    exact ⟨az,(mul_eq_zero.mp h).resolve_left L.hx⟩
  have bz : b≠0 := by
    intro bz
    rw [bz,mul_zero] at h
    exact (mul_ne_zero L.hy az) h.symm
  obtain ⟨i,e⟩:=low_words az bz eq w
  rw [e,←mul_assoc,mul_comm L.x] at h
  exact (non ⟨i,(mul_right_cancel₀ az h).symm⟩).elim

theorem divisible {u v : R} (non : ¬L.basic) (h : L.lat u v)
    (w : mass u v ≤ 4) : (2:R) ∣ u ∧ (2:R) ∣ v := by
  obtain ⟨a,b⟩ := obstruction non h (by
    have := red_card u
    have := red_card v
    unfold mass at w
    omega)
  exact ⟨(red_zero _).mp a,(red_zero _).mp b⟩

end Line

#print axioms Line.obstruction
#print axioms Line.divisible

end
end GolayNeighbour
