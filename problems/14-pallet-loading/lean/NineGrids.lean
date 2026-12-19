import LowVacancy
import ThreeSquares

/-! Exact counts from a pair of four-grid layers and one terminal grid. -/
namespace PalletLoading.Bands
open Grids Samples Lines

variable {W H a b L D F r h u v β α n : ℕ}

private theorem layer (hu : u≤b) (du : a ∣ u) (dr : D≤r)
    (lr : L+r≤W) (la : a ∣ L) (lb : b ∣ L+D)
    (wa : a ∣ W-r) (wb : b ∣ W+D) :
    Cert W (u+b) a b 4 ((W+D)*u + (W-r)*b) := by
  let Z : List Box :=
    [⟨0,0,L+D,u⟩,⟨0,u,L,b⟩,⟨L,b,W-L,u⟩,⟨L+D,0,W-r-L,b⟩]
  have d : b ∣ W-L := by
    rw [show W-L=W+D-(L+D) by omega]
    exact Nat.dvd_sub wb lb
  have al : ∀ p ∈ Z, Aligned a b p := by
    simp only [Z,List.mem_cons,List.not_mem_nil,or_false]
    rintro p (rfl|rfl|rfl|rfl)
    · exact Or.inr ⟨lb,du⟩
    · exact Or.inl ⟨la,dvd_refl _⟩
    · exact Or.inr ⟨d,du⟩
    · exact Or.inl ⟨Nat.dvd_sub wa la,dvd_refl _⟩
  have f : ∀ p ∈ Z, Within W (u+b) p := by
    simp [Z,Within]
    all_goals omega
  have ap : Z.Pairwise Apart := by
    simp [Z,List.pairwise_cons,Apart]
    all_goals omega
  have size : (Z.map Weight).sum=(W+D)*u+(W-r)*b := by
    simp [Z,Weight]
    linarith only [congrArg (fun z => z*u) (Nat.add_sub_of_le (show L≤W by omega)),
      congrArg (fun z => z*b) (Nat.add_sub_of_le (show L≤W-r by omega))]
  rw [←size]
  exact list_cert _ al f ap

theorem nine (hu : u≤b) (hv : v≤b) (du : a ∣ u) (dv : a ∣ v)
    (dr : D≤r) (lr : L+r≤W) (la : a ∣ L) (lb : b ∣ L+D)
    (wa : a ∣ W-r) (wb : b ∣ W+D) (bands : 2≤β)
    (sum : H=u+v+b*β) (rem : u+v+F=2*b) (loss : β*r=a+2*D) :
    Cert W H a b 9 (W*H-(D*F+a*b)) := by
  have t := layer hu du dr lr la lb wa wb
  have s := layer hv dv dr lr la lb wa wb
  have terminal : Cert W (b*(β-2)) a b 1 ((W-r)*(b*(β-2))) :=
    one ⟨0,0,W-r,b*(β-2)⟩ (Or.inl ⟨wa,dvd_mul_right _ _⟩) (by simp [Within])
  have p := (t.above s).above terminal
  have be : b*(β-2)+2*b=b*β := by
    rw [mul_comm 2 b,← mul_add,Nat.sub_add_cancel bands]
  have y : u+b+(v+b)+b*(β-2)=H := by omega
  rw [y] at p
  refine p.weaken (by decide) ?_
  apply Nat.sub_le_iff_le_add.mpr
  apply le_of_eq
  linarith only [congrArg (fun z => z*W) sum,congrArg (fun z => z*D) rem,
    congrArg (fun z => z*(W-r)) be,congrArg (fun z => z*b) loss,
    congrArg (fun z => z*(b*β)) (Nat.sub_add_cancel (show r≤W by omega))]

private theorem unique {A B : ℕ} (ha : 0<a) (cop : a.Coprime b)
    (sa : A<b) (sb : B<a) (eq : H=a*A+b*B) : Lines.Unique a b H A B := by
  refine ⟨eq,?_⟩
  intro i j he
  have c : j=B := by
    rcases le_total B j with h|h
    · have d : a ∣ b*(j-B) := by
        rw [Nat.mul_sub]
        rw [show b*j-b*B=a*A-a*i by omega]
        exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
      have f := cop.dvd_mul_left.mp d
      by_contra bad
      have u := Nat.le_of_dvd (show 0<j-B by omega) f
      have e := Nat.mul_le_mul_left b u
      have w := Nat.mul_lt_mul_of_pos_left sa ha
      rw [Nat.mul_sub,mul_comm b a] at e
      omega
    · have d : a ∣ b*(B-j) := by
        rw [Nat.mul_sub]
        rw [show b*B-b*j=a*i-a*A by omega]
        exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
      have f := cop.dvd_mul_left.mp d
      by_contra bad
      have u := Nat.le_of_dvd (show 0<B-j by omega) f
      omega
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_left ha (by omega),rfl⟩

/-- Every hypothesis is on the input lengths or the displayed cut and height
parameters. The output quantifies over unrestricted real packings. -/
theorem nine_exact (ha : 2<a) (hab : a<b) (cop : a.Coprime b)
    (u0 : u≤b) (v0 : v≤b) (du : a ∣ u) (dv : a ∣ v)
    (dr : D≤r) (lr : L+r≤W) (la : a ∣ L) (lb : b ∣ L+D)
    (bands : 2≤β) (small : β<a) (sum : H=u+v+b*β)
    (rem : u+v+F=2*b) (loss : β*r=a+2*D) (quo : H/b=β+1)
    (ew : b-W%b=D) (eh : b-H%b=F) (mr : W%a=r)
    (diff : D*F<W%b*(H%b)) (area : W*H=(n+1)*(a*b)+D*F) (k : ℕ) :
    RealPacks W H a b k ↔ k≤n := by
  have pa : 0<a := by omega
  have eq : a ∣ W-r := by
    have h := Nat.div_add_mod W a
    exact ⟨W/a,by omega⟩
  have wb : b ∣ W+D := by
    have e := Nat.div_add_mod W b
    have m := Nat.mod_lt W (show 0<b by omega)
    exact ⟨W/b+1,by rw [mul_add,mul_one];omega⟩
  have z := nine u0 v0 du dv dr lr la lb eq wb bands sum rem loss
  have safe : RealPacks W H a b n := by
    rw [area,add_mul n 1,one_mul,show n*(a*b)+a*b+D*F=n*(a*b)+(D*F+a*b) by ring,
      Nat.add_sub_cancel] at z
    exact z.sound pa (by omega)
  refine ⟨?_,fun l => restrict safe l⟩
  intro pack
  by_contra! bad
  have p := restrict pack (show n+1≤k by omega)
  obtain ⟨j,ej⟩ := Nat.dvd_add du dv
  have lt : j<b := by
    have e := Nat.mul_lt_mul_of_pos_right ha (show 0<b by omega)
    by_contra! big
    have g := Nat.mul_le_mul_left a big
    omega
  have fil := unique pa cop lt small (show H=a*j+b*β by omega)
  have i := two_periods p pa hab fil quo (by rw [ew,eh];exact area)
    (by rw [ew,eh];exact diff)
  rw [mr,ew] at i
  omega

#print axioms nine
#print axioms nine_exact
end PalletLoading.Bands
