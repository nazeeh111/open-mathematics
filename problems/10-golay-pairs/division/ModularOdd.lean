import FoldEnergy
import Mirror

/-! The nonwrapping equations modulo an odd half-length suffice.
The proof uses signed folds at the largest nonzero lag. -/
namespace LengthModulus
open Finset hiding fold
open GapFold
set_option maxHeartbeats 3000000
set_option Elab.async false

lemma bridge (x : Word) (n k : ℕ) :
    corr x n k = Golay.corr n k x := by
  have aux (m : ℕ) : ∑ i ∈ range m, x i*x (i+k) =
      ((List.range m).map fun i => x i*x (i+k)).sum := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
      simp
  exact aux (n-k)

def twist (a : ℤ) (d : ℕ) (x : Word) : Word := fun i => a^(i/d)*x i

lemma powers {a : ℤ} (ha : a = 1 ∨ a = -1) (m : ℕ) :
    a^m = 1 ∨ a^m = -1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; rcases ih with h|h <;> rw [h] <;> rcases ha with h|h <;> rw [h] <;> decide

lemma twist_corr {a : ℤ} (ha : a = 1 ∨ a = -1) (d : ℕ) (hd : 0<d)
    (x : Word) (n k : ℕ) (hk : k%d=0) :
    corr (twist a d x) n k = a^(k/d)*corr x n k := by
  unfold corr twist
  rw [mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  have div : (i+k)/d=i/d+k/d := by
    obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero hk
    rw [Nat.add_mul_div_left _ _ hd, Nat.mul_div_cancel_left _ hd]
  rw [div,pow_add]
  rcases powers ha (i/d) with h|h <;> rw [h] <;> ring

lemma zero_lag {x : Word} {n : ℕ} (hx : Golay.binary n x) :
    corr x n 0 = n := by
  unfold corr
  simp only [Nat.sub_zero, Nat.add_zero]
  calc
    _ = ∑ _i ∈ range n, (1:ℤ) := by
      refine sum_congr rfl (fun i hi => ?_)
      rcases hx i (mem_range.mp hi) with h|h <;> rw [h] <;> decide
    _ = _ := by simp

lemma energy_at {x y : Word} {n d : ℕ} (hx : Golay.binary n x)
    (hy : Golay.binary n y) (hd : 0<d) (hn : d<n)
    (last : ∀ j, d<j → j<n → corr x n j + corr y n j = 0)
    {a : ℤ} (ha : a = 1 ∨ a = -1) :
    (∑ r ∈ range d, fold (twist a d x) n d r ^ 2) +
    (∑ r ∈ range d, fold (twist a d y) n d r ^ 2) =
    2*n+2*a*(corr x n d+corr y n d) := by
  rw [energy _ _ _ hd, energy _ _ _ hd, ←sum_add_distrib]
  have eq (k : ℕ) (hk : k ∈ range n) :
      weight d k * corr (twist a d x) n k + weight d k * corr (twist a d y) n k =
       (if 0=k then (2:ℤ)*n else 0) +
       (if d=k then 2*a*(corr x n d+corr y n d) else 0) := by
    by_cases h0 : 0=k
    · subst k
      simp only [weight, if_pos, Nat.zero_mod, twist_corr ha d hd _ n 0 (Nat.zero_mod d),
        zero_lag hx, zero_lag hy, Nat.zero_div, pow_zero, one_mul]
      rw [if_neg (show d≠0 by omega)]
      ring
    by_cases he : d=k
    · subst k
      rw [if_neg h0, if_pos rfl, weight, if_neg (by omega), if_pos (Nat.mod_self _),
        twist_corr ha d hd _ n d (Nat.mod_self _), twist_corr ha d hd _ n d (Nat.mod_self _),
        Nat.div_self hd,pow_one]
      ring
    rw [if_neg h0, if_neg he, weight, if_neg (by omega)]
    by_cases hm : k%d=0
    · have le := Nat.le_of_dvd (show 0<k by omega) (Nat.dvd_of_mod_eq_zero hm)
      rw [if_pos hm, twist_corr ha d hd _ n k hm, twist_corr ha d hd _ n k hm,
        ←mul_add,←mul_add,last k (by omega) (mem_range.mp hk)]
      ring
    · simp [hm]
  rw [sum_congr rfl eq,sum_add_distrib,sum_ite_eq,sum_ite_eq,
      if_pos (mem_range.mpr (show 0<n by omega)),if_pos (mem_range.mpr hn)]

lemma sum_fold (x : Word) (n d : ℕ) (hd : 0<d) :
    ∑ r ∈ range d, fold x n d r = ∑ i ∈ range n, x i := by
  unfold fold
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt i hd))]

lemma fold_zero {f : Word} {d : ℕ} (h : (∑ i ∈ range d, f i ^ 2) ≤ 0) :
    ∀ i<d, f i=0 := by
  intro i hi
  have v := single_le_sum (f:=fun j => f j ^ 2)
    (fun j (_ : j ∈ range d) => sq_nonneg (f j)) (mem_range.mpr hi)
  change f i ^ 2 ≤ _ at v
  nlinarith [sq_nonneg (f i)]

lemma shifted_zero {x : Word} {n d : ℕ} (hd : 0<d)
    (h : ∀ i<d, fold x n d i=0) : ∑ i ∈ range n, x i=0 := by
  rw [←sum_fold x n d hd]
  exact sum_eq_zero (fun i hi => h i (mem_range.mp hi))

lemma folded {x y : Word} {n d : ℕ} (hx : Golay.binary n x)
    (hy : Golay.binary n y) (hd : 0<d) (hn : d<n)
    (last : ∀ j, d<j → j<n → corr x n j+corr y n j=0)
    (dvd : (n:ℤ) ∣ corr x n d+corr y n d)
    (nonzero : corr x n d+corr y n d≠0) :
    ∃ a : ℤ, (a=1 ∨ a= -1) ∧
      (∀ i<d, fold (twist a d x) n d i = 0) ∧
      (∀ i<d, fold (twist a d y) n d i = 0) := by
  obtain ⟨r,hr⟩ := dvd
  have r0 : r≠0 := by intro e; rw [e,mul_zero] at hr; contradiction
  have pos : (0:ℤ)<n := by omega
  obtain ⟨a,sa,neg⟩ : ∃ a : ℤ, (a=1 ∨ a= -1) ∧
      2*n+2*a*(corr x n d+corr y n d) ≤ 0 := by
    rcases lt_or_gt_of_ne r0 with h|h
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hr]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le (show r+1≤0 by omega)]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hr]
      nlinarith [mul_nonneg pos.le (show 0≤r-1 by omega)]
  rw [←energy_at hx hy hd hn last sa] at neg
  have nn (z : Word) : 0≤∑ i ∈ range d, fold (twist a d z) n d i ^ 2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  exact ⟨a,sa,fold_zero (by linarith [nn y]),fold_zero (by linarith [nn x])⟩

lemma mid_mod {m : ℕ} {x : Word} (hx : Golay.binary (2*m) x) :
    (4:ℤ) ∣ corr x (2*m) m + m - ∑ i ∈ range (2*m), x i := by
  have local_step (i : ℕ) (hi : i ∈ range m) :
      (4:ℤ) ∣ x i*x (i+m)+1-(x i+x (m+i)) := by
    have lt := mem_range.mp hi
    rw [Nat.add_comm i m]
    rcases hx i (by omega) with h|h <;>
      rcases hx (m+i) (by omega) with g|g <;> rw [h,g] <;> decide
  have v:=dvd_sum local_step
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib] at v
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at v
  unfold corr
  rw [show 2*m-m=m by omega, two_mul, sum_range_add]
  exact v

lemma sum_mod {m : ℕ} {x y : Word}
    (hx : Golay.binary m x) (hy : Golay.binary m y)
    {a : ℤ} (sa : a=1 ∨ a= -1) (d : ℕ) :
    (4:ℤ) ∣ (∑ i ∈ range m, x i)+(∑ i ∈ range m, y i)-
      ((∑ i ∈ range m, twist a d x i)+(∑ i ∈ range m, twist a d y i)) := by
  rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
  apply dvd_sum
  intro i hi
  unfold twist
  rcases hx i (mem_range.mp hi) with h|h <;>
    rcases hy i (mem_range.mp hi) with g|g <;>
    rcases powers sa (i/d) with t|t <;> rw [h,g,t] <;> decide

lemma antipode {m : ℕ} (hm : 0<m) {d : ℕ} (hd : m≤d)
    {x : Word} {a : ℤ}
    (h : ∀ i<d, fold (twist a d x) (2*m) d i = 0) (i : ℕ) (hi : i<m)
    (use_site : m=d ∨ i=m-1) :
    x i + (if m=d then a*x (m+i) else 0) = 0 := by
  have h1:=h i (by omega)
  unfold fold at h1
  rw [two_mul,sum_range_add] at h1
  have e1 : (∑ j ∈ range m, if j%d=i then twist a d x j else 0)=x i := by
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [Nat.mod_eq_of_lt (show i<d by omega),twist,Nat.div_eq_of_lt (show i<d by omega)]
    · intro j hj ne
      rw [Nat.mod_eq_of_lt (show j<d from lt_of_lt_of_le (mem_range.mp hj) hd), if_neg ne]
  rw [e1] at h1
  by_cases he : m=d
  · subst d
    have e2 : (∑ j ∈ range m, if (m+j)%m=i then twist a m x (m+j) else 0)=
        a*x (m+i) := by
      rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
      · rw [Nat.add_mod_left,Nat.mod_eq_of_lt hi, if_pos rfl,twist,Nat.add_comm m i,
            Nat.add_div_right _ hm,Nat.div_eq_of_lt hi,zero_add,pow_one,Nat.add_comm i m]
      · intro j hj ne
        rw [Nat.add_mod_left,Nat.mod_eq_of_lt (mem_range.mp hj), if_neg ne]
    rw [if_pos rfl]
    rwa [e2] at h1
  · rw [if_neg he]
    -- For d>m use the very last index, whose class is a singleton.
    have top := use_site.resolve_left he
    have e2 : (∑ j ∈ range m, if (m+j)%d=i then twist a d x (m+j) else 0)=0 := by
        apply sum_eq_zero
        intro j hj
        have lj:=mem_range.mp hj
        rw [if_neg]
        by_cases l : m+j<d
        · rw [Nat.mod_eq_of_lt l];omega
        · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (show m+j-d<d by omega)]
          omega
    rwa [e2] at h1

lemma twice_mod {m k : ℕ} (odd : m%2=1) {x y : Word}
    (hx : Golay.binary (2*m) x) (hy : Golay.binary (2*m) y)
    (h : (m:ℤ) ∣ corr x (2*m) k+corr y (2*m) k) :
    ((2*m:ℕ):ℤ) ∣ corr x (2*m) k+corr y (2*m) k := by
  have he : (2:ℤ) ∣ corr x (2*m) k+corr y (2*m) k := by
    unfold corr
    rw [←sum_add_distrib]
    apply dvd_sum
    intro i hi
    have h0:=mem_range.mp hi
    rcases hx i (by omega) with a|a <;> rcases hy i (by omega) with b|b <;>
      rcases hx (i+k) (by omega) with c|c <;> rcases hy (i+k) (by omega) with d|d <;>
      rw [a,b,c,d] <;> decide
  obtain ⟨v,hv⟩:=h
  rw [hv] at he ⊢
  have parity : (m:ℤ)%2=1 := by omega
  have he0 := Int.emod_eq_zero_of_dvd he
  rw [Int.mul_emod,parity,one_mul,Int.emod_emod] at he0
  obtain ⟨j,hj⟩:= Int.dvd_of_emod_eq_zero he0
  refine ⟨j,?_⟩
  rw [hj,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma compress {m : ℕ} (x : Word) {k : ℕ} (hk : k<m)
    {a : ℤ} (rel : ∀ i<m, x i+a*x (m+i)=0) :
    a*corr x (2*m) (m+k) = -corr x m k := by
  rw [corr,corr,show 2*m-(m+k)=m-k by omega,mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have h:=mem_range.mp hi
  rw [show i+(m+k)=m+(i+k) by omega, mul_left_comm a,
    show a*x (m+(i+k))= -x (i+k) by linarith [rel (i+k) (by omega)]]
  ring

theorem odd_half {m : ℕ} (hm : 1<m) (odd : m%2=1) (x y : Golay.Row)
    (hx : Golay.binary (2*m) x) (hy : Golay.binary (2*m) y)
    (res : ∀ k, 0<k → k<2*m →
      (m:ℤ) ∣ Golay.corr (2*m) k x + Golay.corr (2*m) k y) :
    Golay.complementary (2*m) x y := by
  intro k kp kl
  rw [←bridge,←bridge]
  by_contra bad
  let s := (range (2*m)).filter fun j => 0<j ∧ corr x (2*m) j + corr y (2*m) j ≠ 0
  have ns : s.Nonempty := ⟨k,mem_filter.mpr ⟨mem_range.mpr kl,kp,bad⟩⟩
  let d := s.max' ns
  have mem : d ∈ s := max'_mem _ ns
  obtain ⟨lt,dp,ne⟩ := mem_filter.mp mem
  have dn:=mem_range.mp lt
  have last (j : ℕ) (jd : d<j) (jl : j<2*m) : corr x (2*m) j+corr y (2*m) j=0 := by
    by_contra bj
    have e : j∈s := mem_filter.mpr ⟨mem_range.mpr jl,by omega,bj⟩
    exact (not_le.mpr jd) (le_max' _ _ e)
  have h := res d dp dn
  rw [←bridge, ←bridge] at h
  obtain ⟨a,sg,fx,fy⟩:=folded hx hy dp dn last (twice_mod odd hx hy h) ne
  rcases lt_trichotomy d m with lo|mid|hi
  · have z := sum_mod hx hy sg d
    rw [shifted_zero dp fx,shifted_zero dp fy] at z
    have e:=last m lo (by omega)
    have u:=mid_mod hx
    have v:=mid_mod hy
    omega
  · have rel {z : Word} (fz : ∀ i<d, fold (twist a d z) (2*m) d i=0)
        (i : ℕ) (hi : i<m) : z i+a*z (m+i)=0 := by
      have t := antipode (by omega : 0<m) mid.ge fz i hi (Or.inl mid.symm)
      simpa only [if_pos mid.symm] using t
    have half : Golay.complementary m x y := by
      intro j jp jl
      have e:=last (m+j) (by omega) (by omega)
      have u:=congrArg (a*·) e
      dsimp only at u
      rw [mul_add,compress x jl (rel fx),compress y jl (rel fy),mul_zero] at u
      rw [←bridge,←bridge]
      omega
    have even:=Golay.even_length_of_complementary m hm x y
      (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega)) half
    omega
  · have e:=antipode (by omega : 0<m) hi.le fx (m-1) (by omega) (Or.inr rfl)
    rw [if_neg (by omega)] at e
    have u:=hx (m-1) (by omega)
    omega

theorem odd_half_iff {m : ℕ} (hm : 1<m) (odd : m%2=1) (x y : Golay.Row)
    (hx : Golay.binary (2*m) x) (hy : Golay.binary (2*m) y) :
    (∀ k, 0<k → k<2*m →
      (m:ℤ) ∣ Golay.corr (2*m) k x + Golay.corr (2*m) k y) ↔
      Golay.complementary (2*m) x y := by
  refine ⟨odd_half hm odd x y hx hy,?_⟩
  intro h k hk hkn
  rw [h k hk hkn]
  exact dvd_zero _

theorem length170 (x y : Golay.Row)
    (hx : Golay.binary 170 x) (hy : Golay.binary 170 y) :
    (∀ k, 0<k → k<170 →
      (85:ℤ) ∣ Golay.corr 170 k x + Golay.corr 170 k y) ↔
      Golay.complementary 170 x y :=
  odd_half_iff (m:=85) (by decide) (by decide) x y hx hy

#print axioms odd_half
#print axioms odd_half_iff
#print axioms length170
end LengthModulus
