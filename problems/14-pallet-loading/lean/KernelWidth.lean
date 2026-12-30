import KernelFill
import KernelSweep
import KernelPeel

/-! Shortening and extension preserve the exact count after subtracting
H tiles per deleted period. The entire number of periods to remove is
determined by a single integer quotient. -/

namespace PalletLoading.Waste
open Grids Lines Fronts Regions Sweep

variable {a b W H R n m K j : ℕ}

theorem build_of_real (ha : 0<a) (hb : 0<b)
    (area : W*H=n*(a*b)+K) (fit : RealPacks W H a b n) :
    Build W H a b K := (Sweep.of_real ha hb area fit).span.sound

theorem extend (ha : 0<a) (hb : 0<b) (fill : Fill a b H)
    (area : R*H=m*(a*b)+K) (j : ℕ) (small : RealPacks R H a b m) :
    RealPacks (R+j*(a*b)) H a b (m+j*H) := by
  have e : (R+j*(a*b))*H=(m+j*H)*(a*b)+K := by
    rw [add_mul,area]
    ring
  have start := build_of_real ha hb area small
  exact built ha hb e (start.next (Build.strip fill j))

theorem shorten_many (ha : 0<a) (ab : a≤b) (cop : a.Coprime b)
    (long : threshold a b H K≤R) (area : R*H=m*(a*b)+K)
    (fit : RealPacks (R+j*(a*b)) H a b (m+j*H)) : RealPacks R H a b m := by
  have hb := ha.trans_le ab
  have sum (i : ℕ) : (R+i*(a*b))*H=(m+i*H)*(a*b)+K := by
    rw [add_mul,area]; ring
  induction j with
  | zero => simpa using fit
  | succ j ih =>
    have path := Sweep.of_real ha hb (sum (j+1)) fit
    have reduced := Sweep.reduce ha ab cop path (long.trans (Nat.le_add_right _ _))
    rw [Nat.succ_mul,← add_assoc,Nat.add_sub_cancel] at reduced
    exact ih (built ha hb (sum j) reduced)

def retained (a b H K : ℕ) := (K+1)*(Relay.Parallel.duration a b H+6)
def periods (W H a b K : ℕ) := W/(a*b)-retained a b H K
def reducedWidth (W H a b K : ℕ) := W-periods W H a b K*(a*b)
def reducedCount (W H a b n K : ℕ) := n-periods W H a b K*H

private theorem threshold_size (ha : 0<a) (hb : 0<b) (H K : ℕ) :
    K<threshold a b H K := by
  have p := Nat.mul_pos ha hb
  have g : 0<chunk a b H := by have := chunk_large a b H; omega
  exact Nat.le_mul_of_pos_right _ g

theorem width_lt (ha : 0<a) (hb : 0<b) (W H K : ℕ) :
    reducedWidth W H a b K < (retained a b H K+1)*(a*b) := by
  let p := a*b
  let t := retained a b H K
  have pos := Nat.mul_pos ha hb
  have top := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (W/p))
  change W<(W/p+1)*p at top
  change W-(W/p-t)*p<(t+1)*p
  rcases le_or_gt (W/p) t with small|large
  · exact (Nat.sub_le _ _).trans_lt
      (top.trans_le (Nat.mul_le_mul_right _ (by omega)))
  · have e : (W/p+1)*p=(W/p-t)*p+(t+1)*p := by
      rw [← add_mul,show W/p-t+(t+1)=W/p+1 by omega]
    rw [e] at top
    have z := Nat.mul_pos (show 0<t+1 by omega) pos
    change 0<(t+1)*p at z
    omega

private theorem arithmetic (hp : 0<H)
    (eq : W=R+j*(a*b)) (area : W*H=n*(a*b)+K) (size : K<R) :
    j*H<n ∧ R*H=(n-j*H)*(a*b)+K := by
  have extra : K<R*H := size.trans_le (Nat.le_mul_of_pos_right R hp)
  have sum : R*H+j*H*(a*b)=n*(a*b)+K := by
    rw [← area,eq]
    ring
  have pos : j*H<n := by
    by_contra bad
    have := Nat.mul_le_mul_right (a*b) (show n≤j*H by omega)
    omega
  exact ⟨pos,by rw [Nat.sub_mul]; omega⟩

private theorem cut (a b W H K : ℕ) :
    W=reducedWidth W H a b K+periods W H a b K*(a*b) ∧
    (0<periods W H a b K → threshold a b H K≤reducedWidth W H a b K) := by
  let p := a*b
  let T := retained a b H K
  have le : (W/p-T)*p≤W := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
    (Nat.div_mul_le_self W p)
  refine ⟨(Nat.sub_add_cancel le).symm,?_⟩
  change 0<W/p-T → threshold a b H K≤W-(W/p-T)*p
  intro pos
  have e : threshold a b H K=T*p := by
    unfold T p threshold chunk retained
    rw [mul_assoc]
  have h := Nat.div_mul_le_self W p
  have b : T*p+(W/p-T)*p=W/p*p := by
    rw [← add_mul,Nat.add_sub_of_le (show T≤W/p by omega)]
  rw [e]
  omega

/-- All deletions are represented by one quotient. The resulting
instance is positive and has identical waste. Whenever any periods
are removed, the filling test is both necessary and sufficient for
extending an affirmative answer back to the original board. -/
theorem reduce_width (ha : 0<a) (ab : a≤b) (cop : a.Coprime b)
    (hp : 0<H) (wp : 0<W) (hn : 0<n) (area : W*H=n*(a*b)+K) :
    let R := reducedWidth W H a b K
    let t := reducedCount W H a b n K
    0<R ∧ 0<t ∧ R*H=t*(a*b)+K ∧
      (RealPacks W H a b n ↔
        (periods W H a b K=0 ∨ filling a b H=true) ∧ RealPacks R H a b t) := by
  have hb := ha.trans_le ab
  let j := periods W H a b K
  let R := reducedWidth W H a b K
  let t := reducedCount W H a b n K
  obtain ⟨eq,large⟩ := cut a b W H K
  rcases Nat.eq_zero_or_pos j with zero|pos
  · change periods W H a b K=0 at zero
    simpa only [reducedWidth,reducedCount,zero,zero_mul,Nat.sub_zero,or_true,true_or,true_and]
      using (show 0<W ∧ 0<n ∧ W*H=n*(a*b)+K ∧ (RealPacks W H a b n ↔ RealPacks W H a b n)
        from ⟨wp,hn,area,Iff.rfl⟩)
  have long := large pos
  have above : K<R := (threshold_size ha hb H K).trans_le long
  have reduced := arithmetic hp eq area above
  have ne : n=t+j*H := (Nat.sub_add_cancel reduced.1.le).symm
  have width : W=R+j*(a*b) := eq
  refine ⟨by omega,Nat.sub_pos_of_lt reduced.1,reduced.2,?_,?_⟩
  · intro h
    have col := filled cop area (show K<W by omega) h
    have fit : RealPacks (R+j*(a*b)) H a b (t+j*H) := by rw [← width,← ne]; exact h
    exact ⟨Or.inr ((filling_iff hb cop).mpr col),shorten_many ha ab cop long reduced.2 fit⟩
  · rintro ⟨admissible,fit⟩
    have col := (filling_iff hb cop).mp (admissible.resolve_left pos.ne')
    rw [width,ne]
    exact extend ha hb col reduced.2 j fit

#print axioms build_of_real
#print axioms extend
#print axioms shorten_many
#print axioms width_lt
#print axioms reduce_width
end PalletLoading.Waste
