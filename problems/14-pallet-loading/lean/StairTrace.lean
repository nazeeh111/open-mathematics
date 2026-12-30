import StairBand

/-! For any selected row, skip the block of d rows containing it
and sample d+1 other rows. The only horizontal tiles missed by
these samples must all meet the selected row. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset

variable {ι : Type} {W d u v k l : ℕ} {S T : Finset ι} {B : ι → Band}

def height (d : ℕ) := d*(d+2)

def active (S : Finset ι) (B : ι → Band) (s t : ℕ) :=
  ∑ i ∈ S, (B i).load s t

def prefixMass (S : Finset ι) (B : ι → Band) (s t : ℕ) :=
  ∑ i ∈ S, (B i).started s t

def cumulative (S T : Finset ι) (B : ι → Band) (d u v t : ℕ) :=
  u*prefixMass S B d t+v*prefixMass T B (d+1) t

structure Trace (W d u v k l : ℕ) (S T : Finset ι) (B : ι → Band) : Prop where
  separate : Disjoint S T
  hor : (∑ i ∈ S, (B i).mass)=k
  ver : (∑ i ∈ T, (B i).mass)=l
  insideH : ∀ i ∈ S, (B i).high d≤height d
  insideV : ∀ i ∈ T, (B i).high (d+1)≤height d
  capacity : ∀ t, u*active S B d t+v*active T B (d+1) t≤W

private theorem step (B : ι → Band) (S : Finset ι) (s t : ℕ) (hd : 0<d) (le : d≤s) :
    prefixMass S B s (t+d)≤prefixMass S B s t+active S B s (t+d-1) := by
  unfold prefixMass active
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => (B i).ordinary _ _ _ hd le

private theorem grow (p : Trace W d u v k l S T B) (hd : 0<d) (t j : ℕ) :
    cumulative S T B d u v (t+j*d)≤cumulative S T B d u v t+j*W := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc,Nat.succ_mul]
    have x := Nat.mul_le_mul_left u (step B S d (t+j*d) hd le_rfl)
    have y := Nat.mul_le_mul_left v (step B T (d+1) (t+j*d) hd (Nat.le_succ _))
    unfold cumulative at ih ⊢
    linarith only [x,y,ih,p.capacity (t+j*d+d-1)]

private theorem done {k r t : ℕ} (size : (∑ i ∈ S, (B i).mass)=k)
    (inside : ∀ i ∈ S, (B i).high r≤height d) (endAt : height d<t+r) :
    prefixMass S B r t=k := by
  unfold prefixMass
  exact (sum_congr rfl fun i h => Band.all ((inside i h).trans_lt endAt)).trans size

private theorem gap (p : Trace W d u v k l S T B) {x y : ℕ} (low : x≤y) (high : y<x+d) :
    cumulative S T B d u v (x+d+1)≤cumulative S T B d u v x+W+u*active S B d y := by
  have h : prefixMass S B d (x+d+1)≤prefixMass S B d x+active S B d y+active S B d (x+d) := by
    unfold prefixMass active
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun i _ => (B i).extra low high
  have e := step B T (d+1) x (Nat.succ_pos d) le_rfl
  rw [Nat.succ_eq_add_one d,← add_assoc x d 1,Nat.add_sub_cancel] at e
  unfold cumulative
  linarith only [Nat.mul_le_mul_left u h,Nat.mul_le_mul_left v e,p.capacity (x+d)]

theorem Trace.cover (p : Trace W d u v k l S T B) (hd : 0<d) (y : ℕ) (hy : y<height d) :
    u*k+v*l≤(d+1)*W+u*active S B d y := by
  let j := y/d
  let x := j*d
  let last := (d+1)*d
  have low : x≤y := Nat.div_mul_le_self y d
  have high : y<x+d := by
    have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (y/d))
    rw [Nat.succ_mul] at h
    exact h
  have huge : height d=last+d := by unfold height last; ring
  have index : j≤d+1 := by
    apply Nat.le_of_lt_succ
    rw [show j=y/d from rfl,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
    change y<last+d
    rwa [← huge]
  have start : cumulative S T B d u v x≤j*W := by
    have base := grow p hd 0 j
    have z : cumulative S T B d u v 0=0 := by simp [cumulative,prefixMass,Band.none]
    rwa [zero_add,z,zero_add] at base
  have finish : cumulative S T B d u v (last+1)=u*k+v*l := by
    rw [cumulative,done p.hor p.insideH (by omega),done p.ver p.insideV (by omega)]
  rcases lt_or_eq_of_le index with lt|eq
  · have endAt : x+d+1+(d-j)*d=last+1 := by
      have e := congrArg (fun i => i*d) (Nat.add_sub_of_le (show j≤d by omega))
      unfold x last
      linarith only [e]
    have endRows := grow p hd (x+d+1) (d-j)
    rw [endAt,finish] at endRows
    have e := congrArg (fun i => i*W) (Nat.add_sub_of_le (show j≤d by omega))
    linarith only [start,gap p low high,endRows,e]
  · have same : x=last := by unfold x last; rw [eq]
    have acc : prefixMass S B d (x+1)≤prefixMass S B d x+active S B d y := by
      unfold prefixMass active
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => (B i).single low high
    have horiz : prefixMass S B d (x+1)=k := done p.hor p.insideH (by omega)
    have vert : prefixMass T B (d+1) x=l := done p.ver p.insideV (by omega)
    rw [cumulative,vert,eq] at start
    rw [horiz] at acc
    linarith only [start,Nat.mul_le_mul_left u acc]

#print axioms Trace.cover
end PalletLoading.Support.Sampling.Profile.Stairs
