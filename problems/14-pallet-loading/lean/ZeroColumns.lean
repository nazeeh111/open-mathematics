import PhaseCounts
import SamplePeaks
import ThreeSquares
import Normalize

/-! If the nonzero column counts of tiles of width a are all congruent to
one nonzero residue, every stretch between zeros has length divisible by a.
The last theorem uses this obstruction for a family with all sizes except
the short tile side unbounded. -/
namespace PalletLoading.ZeroColumns
open Finset Lines Grids Samples Peaks Phases

variable {n a W H b r c : ℕ} {Z : Fin n → Box}

def blanks (Z : Fin n → Box) (a x : ℕ) : ℕ :=
  ∑ i ∈ range x, if count Z i a = 0 then 1 else 0

private lemma first (Z : Fin n → Box) (a : ℕ) :
    phase Z 0 a (0%a) = count Z 0 a := by
  unfold phase count
  apply sum_congr rfl
  intro i _
  by_cases h : 0 ∈ (Z i).xs
  · have z : (Z i).x = 0 := Nat.eq_zero_of_le_zero (axis_mem.mp h).1
    simp [z, h]
  · simp [h]

private theorem invariant (x : ℕ)
    (pattern : ∀ i ≤ x, count Z i a ≠ 0 → count Z i a % r = c) (pos : c ≠ 0) :
    if count Z x a = 0 then x%a = blanks Z a x%a
    else phase Z x a (blanks Z a x%a) % r = c := by
  induction x with
  | zero =>
    have h : blanks Z a 0 = 0 := by simp [blanks]
    rw [h]
    split
    · rfl
    · rw [first]
      exact pattern 0 le_rfl (by assumption)
  | succ x ih =>
    have prev := ih (fun i hi => pattern i (by omega))
    have inc : blanks Z a (x+1) =
        blanks Z a x + if count Z x a = 0 then 1 else 0 := by
      unfold blanks
      rw [sum_range_succ]
    rw [inc]
    by_cases z : count Z x a = 0
    · rw [if_pos z] at prev ⊢
      have eq := (Nat.ModEq.add_right 1 (show x ≡ blanks Z a x [MOD a] from prev))
      rw [← show (x+1)%a = (blanks Z a x+1)%a from eq]
      split
      · rfl
      · have e := goes Z x a
        have h := phase_le Z x a ((x+1)%a)
        rw [show phase Z (x+1) a ((x+1)%a) = count Z (x+1) a by omega]
        exact pattern _ le_rfl (by assumption)
    · rw [if_neg z] at prev ⊢
      rw [add_zero]
      by_cases stop : count Z (x+1) a = 0
      · rw [if_pos stop]
        by_contra bad
        have h := phase_le Z (x+1) a (blanks Z a x%a)
        rw [stable Z bad] at h
        rw [show phase Z x a (blanks Z a x%a) = 0 by omega, Nat.zero_mod] at prev
        exact pos prev.symm
      · rw [if_neg stop]
        by_cases eq : (x+1)%a = blanks Z a x%a
        · rw [← eq] at prev ⊢
          have p : phase Z x a ((x+1)%a) ≡ count Z x a [MOD r] :=
            prev.trans (pattern _ (by omega) z).symm
          have u : phase Z (x+1) a ((x+1)%a) ≡ count Z (x+1) a [MOD r] := by
            apply Nat.ModEq.add_right_cancel' (count Z x a)
            rw [goes, add_comm (count Z (x+1) a)]
            exact p.add_right _
          exact (show phase Z (x+1) a ((x+1)%a) % r = count Z (x+1) a % r from u).trans
            (pattern _ le_rfl stop)
        · rwa [stable Z eq]

theorem residue (p : Good Z W H a b)
    (pattern : ∀ x < W, count Z x a ≠ 0 → count Z x a % r = c) (pos : c ≠ 0) :
    W%a = blanks Z a W%a := by
  have wall : count Z W a = 0 := by
    have no (i : Fin n) : W ∉ (Z i).xs := by
      intro mem
      have := axis_mem.mp (p.xL i mem)
      omega
    simp [count, no]
  have h := invariant (Z := Z) (a := a) (r := r) W (fun i hi u =>
    pattern i (lt_of_le_of_ne hi (by rintro rfl; contradiction)) u) pos
  rwa [if_pos wall] at h

#print axioms residue

def long (d : ℕ) := 7*d+10
def tall (d : ℕ) := 56*d+79
def wide (d j : ℕ) := 91*d+126+j*(7*long d)
def amount (d j : ℕ) := 104*d+141+j*tall d

private theorem supports (d i v : ℕ) (h : 7*i+long d*v ≤ tall d) :
    14*i+(2*long d+1)*v ≤ 2*tall d+3 ∧
    21*i+(21*d+28)*v ≤ 168*d+231 := by
  have hv : v ≤ 7 := by
    by_contra! high
    have u := Nat.mul_le_mul_left (long d) (show 8 ≤ v by omega)
    unfold long tall at *
    omega
  unfold long tall at *
  ring_nf at h ⊢
  omega

variable {X Y u v d g q : ℕ}

set_option maxHeartbeats 1000000 in
private lemma arithmetic {L F : ℕ}
    (hW : W=g+b*q) (hg : g+4=b) (hb : 10 ≤ b) (hh : H+1=8*b)
    (ar : W*H=(X+Y)*(7*b)+(b+4))
    (inc : 7*Y ≤ 4*v+g*u)
    (hi : 7*X+b*u ≤ (q+1)*H)
    (lo : 7*X+b*v ≤ q*H)
    (hs : 14*X+(2*b+1)*u ≤ (q+1)*(2*H+3))
    (ls : 21*X+L*v ≤ q*F)
    (hL : L+2=3*b) (hF : F+6=3*H) :
    u=3*q+5 ∧ v+3=3*q ∧ 7*Y=4*v+g*u ∧
    14*X+(2*b+1)*u=(q+1)*(2*H+3) ∧ 21*X+L*v=q*F := by
  obtain ⟨s, e⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨t, f⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨p, z⟩ := Nat.exists_eq_add_of_le inc
  have sum : g*s+4*t+b*p = b+4 := by
    have aa := congrArg (g*·) e
    have bb := congrArg (4*·) f
    have cc := congrArg (b*·) z
    have dd := congrArg (fun i => i*(q*H)) hg
    have ff := congrArg (fun i => i*X) hg
    rw [hW] at ar
    clear hi lo inc hs ls hL hF hW hg hb hh e f z
    ring_nf at aa bb cc dd ff ar ⊢
    omega
  have small : s ≤ 2 := by
    by_contra! big
    have h := Nat.mul_le_mul_left g big
    omega
  have eq : u=v+8 := by
    rw [add_mul q 1,one_mul] at e
    rcases lt_trichotomy u (v+8) with h'|h'|h'
    · have w := Nat.mul_le_mul_left b (show u≤v+7 by omega)
      rw [mul_add b v] at w
      omega
    · exact h'
    · have w := Nat.mul_le_mul_left b (show v+9≤u by omega)
      rw [mul_add b v] at w
      omega
  have st : t=s+1 := by
    rw [add_mul q 1,one_mul,eq,mul_add b v] at e
    omega
  have h1 : u ≤ 3*(q+1)+2*s := by
    rw [add_mul q 1,one_mul] at e
    rw [add_mul (2*b),one_mul,mul_assoc 2 b u,add_mul q 1,one_mul,mul_add q,
        mul_left_comm q 2] at hs
    omega
  have h2 : 6*q ≤ 2*v+3*t := by
    have m1 := congrArg (·*v) hL
    have m2 := congrArg (q*·) hF
    dsimp only at m1 m2
    rw [add_mul,mul_assoc 3] at m1
    rw [mul_add,mul_left_comm q 3] at m2
    omega
  have sa : 1 ≤ s := by omega
  have h3 : s=1 ∧ p=0 := by
    have t1 : b*s+b*p=b := by
      have w := congrArg (·*s) hg
      dsimp only at w
      rw [add_mul] at w
      omega
    have t2 : s+p=1 := Nat.eq_of_mul_eq_mul_left (show 0<b by omega)
      (by rw [mul_add,t1,mul_one])
    omega
  obtain ⟨h3,h4⟩ := h3
  have h5 : u=3*q+5 := by omega
  have h6 : v+3=3*q := by omega
  refine ⟨h5,h6,by omega,?_,?_⟩
  · rw [add_mul q 1,one_mul] at e
    rw [add_mul (2*b),one_mul,mul_assoc 2 b u,add_mul q 1,one_mul,mul_add q,
        mul_left_comm q 2]
    omega
  · have m1 := congrArg (·*v) hL
    have m2 := congrArg (q*·) hF
    dsimp only at m1 m2
    rw [add_mul,mul_assoc 3] at m1
    rw [mul_add,mul_left_comm q 3] at m2
    omega

private theorem maxima (P : Good Z W (tall d) 7 (long d))
    (hw : W=(7*d+6)+long d*q)
    (ar : W*tall d=n*(7*long d)+(long d+4)) :
    let U := peak Z W 7 (long d)
    U true=3*q+5 ∧ U false+3=3*q ∧
    7*total Z 7=4*U false+(7*d+6)*U true ∧
    14*total Z (long d)+(2*long d+1)*U true=(q+1)*(2*tall d+3) ∧
    21*total Z (long d)+(21*d+28)*U false=q*(168*d+231) := by
  have lb : 7 < long d := by unfold long; omega
  have g := profile P (by omega) (by omega)
  have w : W/(long d) = q ∧ W%(long d) = 7*d+6 := by
    have l : 7*d+6 < long d := by unfold long; omega
    rw [hw,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt l,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt l]
    exact ⟨by omega,rfl⟩
  have h := g.shape true _ _ _ (by simp [mult,w.2])
    (show Support (tall d) 7 (long d) 14 (2*long d+1) (2*tall d+3) from
      fun i v k => (supports d i v k).1)
  have l := g.shape false _ _ _ (by simp only [mult,Bool.false_eq_true,if_false,w.2]; unfold long; omega)
    (show Support (tall d) 7 (long d) 21 (21*d+28) (168*d+231) from
      fun i v k => (supports d i v k).2)
  have pl : Support (tall d) 7 (long d) 7 (long d) (tall d) := fun _ _ t => t
  have h' := g.shape true _ _ _ (by simp [mult,w.2]) pl
  have l' := g.shape false _ _ _ (by simp only [mult,Bool.false_eq_true,if_false,w.2]; unfold long; omega) pl
  have bd := g.bound
  simp only [size,w.1,w.2,if_true,Bool.false_eq_true,if_false,add_zero,
    show long d-(7*d+6)=4 by unfold long; omega] at h l h' l' bd
  rw [← P.tile_total (by omega)] at ar
  exact arithmetic hw (by unfold long; omega) (by unfold long; omega)
    (by unfold tall long; omega) ar bd h' l' h l
    (by unfold long; omega) (by unfold tall; omega)

private theorem by_sample (P : Good Z W (tall d) 7 (long d))
    (hw : W=(7*d+6)+long d*q)
    (ar : W*tall d=n*(7*long d)+(long d+4))
    (i : ℕ) (ib : i<long d) :
    (∀ x ∈ cols W (long d) i, count Z x 7 ≠ 0 → count Z x 7 % 2 = 1) ∧
    (∑ x ∈ cols W (long d) i, if count Z x 7 = 0 then 1 else 0)
      = if i<7*d+6 then 0 else 1 := by
  let U := peak Z W 7 (long d)
  let val (j : ℕ) := if j<7*d+6 then U true else U false
  let S := cols W (long d) i
  have lb : 7 < long d := by unfold long; omega
  have l : 7*d+6 < long d := by unfold long; omega
  have w : W/(long d) = q ∧ W%(long d) = 7*d+6 := by
    rw [hw,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt l,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt l]
    exact ⟨by omega,rfl⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := maxima P hw ar
  have major (j : ℕ) (hj : j<long d) : uses Z W 7 (long d) j ≤ val j := by
    unfold val
    split
    · exact le_sup (f:=uses Z W 7 (long d))
        (show j ∈ Peaks.band W (long d) true by simp [Peaks.band,w.2]; assumption)
    · exact le_sup (f:=uses Z W 7 (long d))
        (show j ∈ Peaks.band W (long d) false by simp [Peaks.band,w.2,axis_mem]; omega)
  have sum : ∑ j ∈ range (long d), val j = 7*total Z 7 := by
    have pred : (range (long d)).filter (fun j => j<7*d+6) = range (7*d+6) := by
      ext; simp; omega
    have post : (range (long d)).filter (fun j => ¬ j<7*d+6) =
        axis (7*d+6) 4 := by
      ext; simp [axis_mem,long]; omega
    rw [h3]
    unfold val
    rw [← sum_filter_add_sum_filter_not (range (long d)) (fun j => j<7*d+6),pred,post]
    rw [sum_congr (s₂:=range (7*d+6)) (g:=fun _ => U true) rfl
        (fun j hj => if_pos (mem_range.mp hj)),
        sum_congr (s₂:=axis (7*d+6) 4) (g:=fun _ => U false) rfl
        (fun j hj => if_neg (not_lt.mpr (axis_mem.mp hj).1))]
    simp [U,add_comm]
  have vert : ∑ x ∈ S, count Z x 7 = val i := by
    change uses Z W 7 (long d) i = val i
    by_contra bad
    have u := sum_lt_sum (s:=range (long d)) (f:=uses Z W 7 (long d)) (g:=val)
      (fun j hj => major j (mem_range.mp hj))
      ⟨i,mem_range.mpr ib,lt_of_le_of_ne (major i ib) bad⟩
    rw [sum,total_uses P (by omega)] at u
    omega
  have hor : ∑ x ∈ S, count Z x (long d) = total Z (long d) := P.count_total ib
  have size : S.card = q + (if i<7*d+6 then 1 else 0) := by
    have h := residue_count ib W
    rw [w.2,w.1] at h
    unfold S cols
    split_ifs at h ⊢ <;> omega
  have sat (p u A : ℕ) (support : Support (tall d) 7 (long d) p u A)
      (eq : p*total Z (long d)+u*val i=S.card*A)
      (x : ℕ) (hx : x ∈ S) :
      p*count Z x (long d)+u*count Z x 7=A := by
    by_contra bad
    have upper (z : ℕ) := support _ _ (line P (by omega) z)
    have h := sum_lt_sum (s:=S)
      (f:=fun y => p*count Z y (long d)+u*count Z y 7) (g:=fun _ => A)
      (fun y _ => upper y) ⟨x,hx,lt_of_le_of_ne (upper x) bad⟩
    rw [sum_add_distrib,← mul_sum,← mul_sum,hor,vert,sum_const,smul_eq_mul] at h
    exact h.ne eq
  by_cases h : i < 7*d+6
  · have eq := sat 14 (2*long d+1) (2*tall d+3)
      (fun i v k => (supports d i v k).1) (by simpa [size,val,h,U] using h4)
    have odd (x) (hx : x ∈ S) : count Z x 7 % 2 = 1 := by
      have t := eq x hx
      rw [add_mul,one_mul, mul_assoc] at t
      omega
    refine ⟨fun x hx _ => odd x hx,?_⟩
    rw [if_pos h]
    exact sum_eq_zero fun x hx => if_neg (by have := odd x hx; omega)
  · have eq := sat 21 (21*d+28) (168*d+231)
      (fun i v k => (supports d i v k).2) (by simpa [size,val,h,U] using h5)
    have few (x) (hx : x ∈ S) : count Z x 7 = 0 ∨ count Z x 7 = 3 := by
      have z := eq x hx
      have w' := line P (by omega) x
      unfold tall long at z w'
      ring_nf at z w'
      omega
    refine ⟨fun x hx _ => by have := few x hx; omega,?_⟩
    have all : 3*(∑ x ∈ S, if count Z x 7 = 0 then 1 else 0) +
        (∑ x ∈ S, count Z x 7) = ∑ _x ∈ S, 3 := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have := few x hx
      split_ifs <;> omega
    rw [vert, sum_const, smul_eq_mul, size, if_neg h] at all
    rw [if_neg h]
    change (∑ x ∈ S, if count Z x 7 = 0 then 1 else 0) = 1
    simp only [val,h,if_false,U] at all
    omega

theorem exclude (d j : ℕ) :
    ¬ RealPacks (wide d j) (tall d) 7 (long d) (amount d j+1) := by
  intro pack
  obtain ⟨Z,P⟩ := integer_boxes pack
  have ww : wide d j=7*d+6+long d*(12+7*j) := by unfold wide long; ring
  have ar : wide d j*tall d=(amount d j+1)*(7*long d)+(long d+4) := by
    unfold wide amount long tall
    ring
  have lb : 7<long d := by unfold long; omega
  have cut := residue (r:=2) (c:=1) P (fun x hx => by
    have xb : x%long d < long d := Nat.mod_lt _ (by omega)
    exact (by_sample P ww ar _ xb).1 x (by simp [cols,res,axis_mem,hx])) (by decide)
  have zeros : blanks Z 7 (wide d j)=4 := by
    have grouped : blanks Z 7 (wide d j) =
        ∑ i ∈ range (long d), ∑ x ∈ cols (wide d j) (long d) i,
          if count Z x 7 = 0 then 1 else 0 := by
      unfold cols res
      simp_rw [sum_filter]
      rw [sum_comm]
      have e : axis 0 (wide d j)=range (wide d j) := by ext; simp [axis_mem]
      rw [e]
      exact sum_congr rfl fun x _ => by simp [sum_ite_eq,Nat.mod_lt _ (by omega : 0<long d)]
    have post : (range (long d)).filter (fun i => ¬ i<7*d+6) = axis (7*d+6) 4 := by
      ext; simp [axis_mem,long]; omega
    rw [grouped,sum_congr rfl (fun i hi => (by_sample P ww ar i (mem_range.mp hi)).2)]
    have opp (i : ℕ) : (if i < 7*d+6 then 0 else 1 : ℕ) = (if ¬ i < 7*d+6 then 1 else 0) := by split_ifs <;> rfl
    simp_rw [opp]
    rw [← sum_filter,post]
    simp
  have width : wide d j%7=0 := by
    unfold wide
    rw [show j*(7*long d)=7*(j*long d) by ring]
    omega
  rw [zeros,width] at cut
  contradiction

private def ht (b x y c r : ℕ) : Box := ⟨x,y,b*c,7*r⟩
private def vt (b x y c r : ℕ) : Box := ⟨x,y,7*c,b*r⟩

private lemma ah (b x y c r : ℕ) : Aligned 7 b (ht b x y c r) :=
  .inr ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
private lemma av (b x y c r : ℕ) : Aligned 7 b (vt b x y c r) :=
  .inl ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

private def base (d : ℕ) :=
  let b := long d
  let K := 3*d+4
  let R := 2*d+3
  [ht b 0 0 11 R, ht b 0 (7*R) 6 K, vt b 0 (7*(K+R)) (6*d+8) 3,
   ht b (42*d+56) (7*R+3*b) 7 K, vt b (6*b) (7*R) (6*d+8) 2,
   vt b (6*b) (7*R+2*b) (7*d+9) 1, ht b (84*d+116) (2*b) 1 R,
   vt b (11*b) 0 (2*d+2) 2]

set_option maxHeartbeats 1300000 in
private theorem lower (d j : ℕ) :
    RealPacks (wide d j) (tall d) 7 (long d) (amount d j) := by
  have al : ∀ x ∈ base d, Aligned 7 (long d) x := by simp [base,ah,av]
  have ft : ∀ x ∈ base d, Within (91*d+126) (tall d) x := by
    simp [base,Within,ht,vt,tall,long]
    all_goals omega
  have sep : (base d).Pairwise Apart := by
    simp [base,List.pairwise_cons,Apart,ht,vt,long]
    all_goals omega
  let wide' := j*(7*long d)
  let l : Box := ⟨0,0,wide',7*(5*d+7)⟩
  let v : Box := ⟨0,0,wide',long d*3⟩
  have a : Aligned 7 (long d) l :=
    .inr ⟨dvd_mul_of_dvd_right (dvd_mul_left _ _) _,dvd_mul_right _ _⟩
  have b : Aligned 7 (long d) v :=
    .inl ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _,dvd_mul_right _ _⟩
  have aa : Within wide' (7*(5*d+7)) l := by simp [l,Within]
  have bb : Within wide' (long d*3) v := by simp [v,Within]
  have high : 7*(5*d+7)+long d*3=tall d := by unfold long tall; omega
  have ext := (one l a aa).above (one v b bb)
  rw [high] at ext
  have r' := (list_cert _ al ft sep).next ext
  have cnt : ((base d).map Weight).sum+(l.w*l.h+v.w*v.h)=amount d j*(7*long d) := by
    simp only [base,ht,vt,l,v,Weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      amount,tall,wide',long]
    ring
  rw [cnt] at r'
  exact r'.sound (by decide) (by unfold long; omega)

theorem sharp (d j n : ℕ) :
    RealPacks (wide d j) (tall d) 7 (long d) n ↔ n ≤ amount d j := by
  refine ⟨fun pack => ?_, fun h => restrict (lower d j) h⟩
  by_contra! bad
  exact exclude d j (restrict pack (by omega))

theorem original (A B a b n d j g : ℕ) (hg : 0<g) (da : g ∣ a) (db : g ∣ b)
    (w : A/g=wide d j) (h : B/g=tall d) (x : a/g=7) (y : b/g=long d) :
    RealPacks A B a b n ↔ n≤amount d j := by
  rw [normalize_factor hg da db,w,h,x,y]
  exact sharp d j n

#print axioms exclude
#print axioms sharp
#print axioms original

end PalletLoading.ZeroColumns
