import GridFloors
import GridSweep

/-! The unbounded case with no returns. Both the number of rows
and the number of steps in a boundary are parameters. -/

namespace PalletLoading.Staggered
open Finset

variable {a b d m q s t i j K h : ℕ}

def stock (a b d s m q i j : ℕ) :=
  if i = s then loadAt m q j*b else run s (demands a m q) i j*d

theorem specification (sp : 0<s) (sa : s<a) (qm : q≤m) (qp : 0<q)
    (eq : s*t=m*a+q) : Segment s t q (demands a m q) := by
  refine ⟨sp,demands_sum qp eq,?_,?_⟩
  · intro j _
    have u := Nat.le_mul_of_pos_left a (load_pos qm qp j)
    unfold demands
    omega
  · intro j _
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (load_dec _ _ j)) _

theorem stock_bound (side : b=d*a+1) (r : Segment s t q (demands a m q))
    (hj : j<q) (hi : i≤s) : stock a b d s m q i j ≤ loadAt m q j*b := by
  unfold stock
  split_ifs with h
  · exact le_refl _
  have u := r.before_last hj (show i<s by omega)
  change run s (demands a m q) i j < loadAt m q j*a+1 at u
  have le := Nat.mul_le_mul_right d (show run s (demands a m q) i j ≤ loadAt m q j*a by omega)
  rw [side,show loadAt m q j*(d*a+1)=loadAt m q j*a*d+loadAt m q j by ring]
  omega

theorem stock_high (side : b=d*a+1) (r : Segment s t q (demands a m q))
    (cap : m≤q*d) (qp : 0<q) (i j : ℕ) :
    stock a b d s m q i j ≤ run s (demands a m q) i j*d := by
  unfold stock
  split_ifs with e
  · subst i
    rw [r.full,side,demands]
    have := load_le cap qp j
    ring_nf
    omega
  exact le_refl _

theorem staggered_sweep (side : b=d*a+1) (sp : 0<s) (sa : s<a)
    (qp : 0<q) (qm : q≤m) (eq : s*t=m*a+q) (cap : m≤q*d) (wide : m≤q*K) :
    Sweep a b d t q (K*b) s (rise s (demands a m q)) (stock a b d s m q) := by
  have r := specification sp sa qm qp eq
  refine ⟨sp,qp,?_,?_,?_,?_⟩
  · intro i hi
    refine ⟨side,rise_zero _ _ _,r.last _,?_,?_,?_,?_⟩
    · intro j hj
      exact ⟨r.steps hj _ _,r.right_bound hj _⟩
    · intro j hj
      have mx := Nat.mul_le_mul_right b (load_le wide qp j)
      exact ⟨(stock_bound side r hj hi.le).trans mx,(stock_bound side r hj hi).trans mx⟩
    · intro j hj
      have z := balance s (demands a m q) i j
      have ord := r.steps hj i i
      have form : run s (demands a m q) (i+1) j =
          run s (demands a m q) i j +
          (rise s (demands a m q) i (j+1)-rise s (demands a m q) i j) := by omega
      refine le_trans (stock_high side r cap qp (i+1) j) ?_
      rw [form,Nat.add_mul,show stock a b d s m q i j =
        run s (demands a m q) i j*d by simp [stock,hi.ne]]
    · intro j hj
      by_cases e : i+1=s
      · refine le_trans (stock_bound side r hj hi.le) ?_
        rw [e]
        simp only [stock,if_true]
        exact Nat.mul_le_mul_right _ (load_dec m q j)
      simp only [stock,if_neg e,if_neg hi.ne]
      exact Nat.mul_le_mul_right _ (r.shift hj i)
  · intro i _ j hj
    exact r.steps hj (i+1) i
  · intro j _
    simp [stock,show 0≠s by omega,run,field]
  · intro j _
    simp [stock]

theorem no_returns (side : b=d*a+1) (sp : 0<s) (sa : s<a)
    (qp : 0<q) (qa : q<a) (qm : q≤m) (eq : s*t=m*a+q)
    (cap : m≤q*d) (wide : m≤q*K) (h n : ℕ) :
    RealPacks ((K*a+t)*b) (((h+1)*a+s)*b) a b n ↔
      n ≤ ((K*a+t)*b)*(((h+1)*a+s)*b)/(a*b) := by
  have sw := staggered_sweep side sp sa qp qm eq cap wide
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have w : b ∣ K*b := dvd_mul_left _ _
  have lo : q*d ≤ (h+1)*b := by
    have u := Nat.mul_le_mul_right d qa.le
    have v : b ≤ (h+1)*b := Nat.le_mul_of_pos_left b (Nat.succ_pos h)
    rw [Nat.mul_comm a] at u
    omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le lo
  have ht : s*b+q*(d*a)+z*a = ((h+1)*a+s)*b := by
    rw [show s*b+q*(d*a)+z*a=s*b+(q*d+z)*a by ring,←hz]
    ring
  have ts : total q (stock a b d s m q s) = m*b := by
    simp only [total,stock,if_true,← sum_mul]
    exact congrArg (· * b) (load_sum m qp)
  have cnt : s*(t*b) < total q (stock a b d s m q s)*a+a*b := by
    rw [ts,← Nat.mul_assoc s,eq,Nat.add_mul,show m*a*b=m*b*a by ring]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right qa bp) _
  have out := sw.exact_count ap bp w (dvd_mul_left a z) cnt n
  rw [ht,show t*b+K*b*a=(K*a+t)*b by ring] at out
  exact out

theorem original {A B U V g : ℕ} (gp : 0<g) (gu : g ∣ U) (gv : g ∣ V)
    (width : A/g=(K*a+t)*b) (height : B/g=((h+1)*a+s)*b)
    (short : U/g=a) (long : V/g=b) (side : b=d*a+1)
    (sp : 0<s) (sa : s<a) (qp : 0<q) (qa : q<a) (qm : q≤m)
    (eq : s*t=m*a+q) (cap : m≤q*d) (wide : m≤q*K) (n : ℕ) :
    RealPacks A B U V n ↔ n≤((K*a+t)*b)*(((h+1)*a+s)*b)/(a*b) := by
  rw [normalize_factor gp gu gv,width,height,short,long]
  exact no_returns side sp sa qp qa qm eq cap wide h n

theorem example970 (n : ℕ) : RealPacks 667 368 11 23 n ↔ n≤970 :=
  no_returns (K:=2) (t:=7) (s:=5) (q:=2) (a:=11) (b:=23) (d:=2) (m:=3)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (by decide) (by decide) 0 n

#print axioms staggered_sweep
#print axioms no_returns
#print axioms original
#print axioms example970
end PalletLoading.Staggered
