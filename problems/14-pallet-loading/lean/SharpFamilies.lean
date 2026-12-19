import TwelveGrids
import MiddleDrop
import ColumnTracks

/-! Both extremal families, in the original model of real translations
and independent turns. All height and width hypotheses are arithmetic. -/
namespace PalletLoading.Phases
open Lines Regions Grids

variable {a b i k s A B u v W H n : ℕ}

def side (a b s i : ℕ) := (3*a-4)*b+s+i*(a*b)

private theorem residue_b (b0 : 5≤b) (hi : s≤3) (a i : ℕ) :
    side a b s i % b=s := by
  have n : i*(a*b) ≡ 0 [MOD b] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_left b a) i)
  have e : side a b s i ≡ s [MOD b] := by
    have p : (3*a-4)*b ≡ 0 [MOD b] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left b _)
    simpa only [side,zero_add,add_zero] using (p.add_right s).add n
  exact Eq.trans e (Nat.mod_eq_of_lt (by omega))

private theorem residue_a (a0 : 5≤a) (hi : s≤3) (bk : b=a*k+1) (i : ℕ) :
    side a b s i % a=a-(4-s) := by
  have b1 : b ≡ 1 [MOD a] := by rw [bk]; simp [Nat.ModEq,Nat.mul_add_mod]
  have n : i*(a*b) ≡ 0 [MOD a] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right a b) i)
  have e : side a b s i ≡ 3*a-4+s [MOD a] := by
    simpa only [side,mul_one,add_zero] using ((b1.mul_left (3*a-4)).add_right s).add n
  unfold Nat.ModEq at e
  rw [e,show 3*a-4+s=a*2+(a-(4-s)) by omega,Nat.mul_add_mod,
    Nat.mod_eq_of_lt (by omega)]

private theorem shape_cop (bk : b=a*k+1) : a.Coprime b := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  have q := Nat.dvd_sub (Nat.gcd_dvd_right a b)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) k)
  rwa [show b-a*k=1 by omega] at q

private theorem area_mod (cop : a.Coprime b) (ha : 5≤a)
    (m : W%a=a-1) (h : H%a=a-3) (w : W%b=3) (y : H%b=1) :
    W*H ≡ 3 [MOD a*b] := by
  have aa : W*H ≡ 3 [MOD a] := by
    have ar : (a-1)*(a-3)=a*(a-4)+3 := by
      linarith only [congrArg (fun p => p*(a-3)) (show a-1+1=a by omega),
        congrArg (fun p => a*p) (show a-3=a-4+1 by omega),
        show a-3+3=a by omega]
    unfold Nat.ModEq
    rw [Nat.mul_mod,m,h,ar,Nat.mul_add_mod]
  have bb : W*H ≡ 3 [MOD b] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod,w,y,mul_one]
  rcases le_total (W*H) 3 with e|e
  · exact (Nat.modEq_iff_dvd' e).mpr
      (cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' e).mp aa)
        ((Nat.modEq_iff_dvd' e).mp bb))
  · exact ((Nat.modEq_iff_dvd' e).mpr
      (cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' e).mp aa.symm)
        ((Nat.modEq_iff_dvd' e).mp bb.symm))).symm

private theorem combine (ha : 5≤a) (hb : 5≤b)
    (mod : W*H ≡ 3 [MOD a*b]) (plan : Build W H a b (a*b+3))
    (deny : W*H=n*(a*b)+3 → ¬RealPacks W H a b n) :
    RealPacks W H a b n ↔ n*(a*b)+(a*b+3)≤W*H := by
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have pp := Nat.mul_le_mul ha hb
  constructor
  · intro p
    have top := upper p bp
    have mm : W*H ≡ n*(a*b)+3 [MOD a*b] := by
      have q : n*(a*b) ≡ 0 [MOD a*b] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      exact mod.trans (by simpa only [zero_add] using (q.add_right 3).symm)
    have down := mm.symm.le_of_lt_add (by omega)
    have lt : n*(a*b)+3<W*H := by
      exact lt_of_le_of_ne down (fun e => deny e.symm p)
    have := mm.symm.add_le_of_lt lt
    omega
  · intro good
    exact plan.round ap bp (by omega)

private theorem entire (ha : 5≤a) (bk : b=a*k+1) (s : ℕ) (lo : 1≤s) (hi : s≤3) :
    Fill a b (side a b s 0) := by
  have a1 : a∣b-1 := by rw [show b-1=a*k by omega];exact dvd_mul_right _ _
  have use : a∣(a-s)*b+s := by
    rw [show (a-s)*b+s=(a-s)*(b-1)+a by
      have hb : b-1+1=b := by omega
      have := congrArg (fun t => (a-s)*t) hb
      dsimp only at this
      rw [mul_add,mul_one] at this
      omega]
    exact dvd_add (dvd_mul_of_dvd_right a1 _) (dvd_refl a)
  obtain ⟨q,f⟩ := use
  refine ⟨q,2*a+s-4,?_⟩
  rw [side,zero_mul,add_zero,mul_comm q,← f,
    show 3*a-4=a-s+(2*a+s-4) by omega,add_mul]
  omega

theorem lower_plus (ha : 5≤a) (ab : a<b) (bk : b=a*k+1) (i : ℕ) :
    Build (side a b 3 i) (side a b 1 0) a b (a*b+3) := by
  have z := twelve ha ab (show a∣b-1 by rw [show b-1=a*k by omega];exact dvd_mul_right _ _)
  have t := Build.strip (entire ha bk 1 (by decide) (by decide)) i
  rw [side,zero_mul,add_zero] at t
  simpa only [side,zero_mul,add_zero] using z.next t

theorem lower_minus (ha : 5≤a) (ab : a<b) (bk : b=a*k+1) (i : ℕ) :
    Build (side a b 1 i) (side a b 3 0) a b (a*b+3) := by
  have z := twelve ha ab (show a∣b-1 by rw [show b-1=a*k by omega];exact dvd_mul_right _ _)
  have t := Build.strip (entire ha bk 3 (by decide) (by decide)) i
  rw [side,zero_mul,add_zero] at t
  simpa only [side,zero_mul,add_zero] using z.turn.next t

theorem plus_exact (ha : 5≤a) (ab : a<b) (bk : b=a*k+1) (i n : ℕ) :
    let W := side a b 3 i
    let H := side a b 1 0
    RealPacks W H a b n ↔ n*(a*b)+(a*b+3)≤W*H := by
  have hb : 5≤b := by omega
  have cop := shape_cop bk
  have pat : Phases.Pattern a b (side a b 3 i) (side a b 1 0) false := by
    simp only [Phases.Pattern,Bool.false_eq_true,if_false]
    exact ⟨residue_a ha (s:=3) (by decide) bk i,residue_a ha (s:=1) (by decide) bk 0,
      residue_b hb (by decide) a i,residue_b hb (by decide) a 0⟩
  have d : HighWall a b 1 (side a b 1 0) false := by
    refine ⟨ha,hb,cop,by decide,by omega,?_,?_⟩
    · simp [Nat.ModEq,bk,Nat.mul_add_mod]
    · simp [side]
  exact combine ha hb (area_mod cop ha pat.1 pat.2.1 pat.2.2.1 pat.2.2.2)
    (lower_plus ha ab bk i) (fun area => cannot d pat area)

theorem minus_exact (ha : 5≤a) (ab : a<b) (bk : b=a*k+1) (i n : ℕ) :
    let W := side a b 1 i
    let H := side a b 3 0
    RealPacks W H a b n ↔ n*(a*b)+(a*b+3)≤W*H := by
  have hb : 5≤b := by omega
  have cop := shape_cop bk
  have pat : Phases.Pattern b a (side a b 1 i) (side a b 3 0) true := by
    simp only [Phases.Pattern,if_true]
    exact ⟨residue_b hb (by decide) a i,residue_b hb (by decide) a 0,
      residue_a ha (s:=1) (by decide) bk i,residue_a ha (s:=3) (by decide) bk 0⟩
  have kp : 0<k := by by_contra! e;rw [show k=0 by omega,mul_zero] at bk;omega
  have h := Nat.mul_le_mul_right k ha
  have sm : 3*k<b := by omega
  have d : HighWall b a k (side a b 3 0) true := by
    refine ⟨hb,ha,cop.symm,kp,sm,?_,?_⟩
    · simp only [if_true,← bk,Nat.ModEq,Nat.mod_self,Nat.zero_mod]
    · simp only [side,zero_mul,add_zero,if_true]
      linarith only [congrArg (fun t => t*b) (show 3*a-4+4=3*a by omega),
        congrArg (fun t => t*a) (show 3*b-4*k+4*k=3*b by omega),bk]
  have am := area_mod cop ha pat.2.2.2 pat.2.2.1 pat.2.1 pat.1
  rw [mul_comm (side a b 3 0)] at am
  refine combine ha hb am (lower_minus ha ab bk i) ?_
  intro area p
  rw [mul_comm a b] at area
  exact cannot d pat area (flip_tiles p)


/-- Both sharp families after gcd division, flooring and either permutation
of the pallet and tile axes. The smaller member of the transposed pair at
index zero is already covered by the other family. -/
theorem original_sharp (A B u v n : ℕ) (hu : 0<u) :
    let g := u.gcd v
    let a := min (u/g) (v/g)
    let b := max (u/g) (v/g)
    let W := max (A/g) (B/g)
    let H := min (A/g) (B/g)
    5≤a → a<b → ∀ k i, b=a*k+1 →
    (W=side a b 3 i ∧ H=side a b 1 0 ∨ W=side a b 1 i ∧ H=side a b 3 0) →
    (RealPacks A B u v n ↔ n*(a*b)+(a*b+3)≤W*H) := by
  intro g a b W H ha ab k i bk which
  refine (normalize_gcd hu).trans (Fronts.sorted_iff.trans ?_)
  change RealPacks W H a b n ↔ n*(a*b)+(a*b+3)≤W*H
  rcases which with ⟨w,h⟩|⟨w,h⟩
  · rw [w,h]
    exact plus_exact ha ab bk i n
  · rw [w,h]
    exact minus_exact ha ab bk i n

theorem lower_49512 : RealPacks 49512 124 5 11 111626 :=
  (minus_exact (a:=5) (b:=11) (k:=2) (by decide) (by decide) rfl 898 111626).mpr
    (by decide)

theorem next_49512 : ¬RealPacks 49512 124 5 11 111627 :=
  fun p => absurd
    ((minus_exact (a:=5) (b:=11) (k:=2) (by decide) (by decide) rfl 898 111627).mp p)
    (by decide)

#print axioms original_sharp
#print axioms lower_49512
#print axioms next_49512
#print axioms plus_exact
#print axioms minus_exact
end PalletLoading.Phases
