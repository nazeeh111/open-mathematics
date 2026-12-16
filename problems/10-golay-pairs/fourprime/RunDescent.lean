import PrimeOrders
import SupportCompression

/-! From a regular agreement polynomial to an actual shorter
aperiodic pair, for arbitrary run length dividing the half-length. -/
open Polynomial Golay GolaySelector FromGolay ReciprocalSelector HalfDescent
open NormalizedPair SupportCompression

namespace FourPrimeSearch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
local notation "F" => ZMod 2

def encodes : ℕ → (ℕ → Bool) → ℕ
 | 0, _ => 0
 | n+1, f => 2 * encodes n (fun i => f (i+1)) + (if f 0 then 1 else 0)

theorem encoded {i n : ℕ} (f : ℕ → Bool) (lt : i<n) :
    (encodes n f).testBit i=f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [encodes]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases h : f 0 <;> simp
    | succ i =>
      rw [Nat.testBit_succ]
      let x := encodes n (fun j => f (j+1))
      have e : (2*x+(if f 0 then 1 else 0))/2=x := by split <;> omega
      rw [e]
      exact ih (fun j => f (j+1)) (by omega)

variable {d m n : ℕ}

private theorem block_index (pos : 0<d) (j : ℕ) :
    d*(j/d) ≤ j ∧ j < d*(j/d)+d := by
  have a := Nat.mul_div_le j d
  have b := Nat.mod_lt j pos
  have c := Nat.mod_add_div j d
  omega

private theorem idx {j k : ℕ} (lo : d*k≤j) (hi : j<d*k+d) :
    j/d=k := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm];exact lo
  · rw [Nat.mul_comm,Nat.mul_succ];exact hi

theorem regular_bits {r s : Row} (hd : 0<d)
    (poly : A n r s*(1+X^d)=Full n) (i : ℕ) (hi : i<n) :
    r i=s i ↔ i/d%2=0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have eq := congrArg (fun f : F[X] => f.coeff i) poly
    simp only [mul_add,mul_one,coeff_add,coeff_mul_X_pow',A,Low,
      mask_coeff,full_coeff,hi,if_true] at eq
    by_cases h : d ≤ i
    · have q := block_index hd i
      have pp : 0 < i/d := Nat.div_pos h hd
      have back : (i-d)/d=i/d-1 := by
        apply idx <;> rw [Nat.mul_sub,Nat.mul_one] <;> omega
      have t := ih (i-d) (by omega) (by omega)
      rw [back] at t
      by_cases first : r i=s i <;> by_cases prev : r (i-d)=s (i-d) <;>
        simp [h,agree,hi,show i-d<n by omega,first,prev,show (1:F)+1=0 by decide] at eq t ⊢ <;> omega
    · have z : i/d=0 := Nat.div_eq_of_lt (by omega)
      by_cases a : r i=s i <;> simp [z,h,agree,hi,a] at eq ⊢

def runs (m d : ℕ) := encodes (2*m) (fun i => decide (i/d%2=0))

private theorem place_ok (hd : 0<d) {i : ℕ} (hi : i<m) :
    place d 0 i<2*m ∧ (runs m d).testBit (place d 0 i)=true := by
  have q := block_index hd i
  have e : place d 0 i < 2*m := by simp only [place];omega
  have forward : place d 0 i/d=i/d+i/d := by
    apply idx <;> rw [Nat.mul_add] <;> simp only [place] <;> omega
  refine ⟨e,?_⟩
  rw [runs,encoded _ e,decide_eq_true_eq,forward]
  omega

private theorem place_cover (hd : 0<d) (dvd : d ∣ m)
    {j : ℕ} (hj : j<2*m) (b : (runs m d).testBit j=true) :
    ∃ i, i<m ∧ place d 0 i=j := by
  rw [runs,encoded _ hj,decide_eq_true_eq] at b
  let k := (j/d)/2
  have e : j/d=k+k := by unfold k;omega
  have q := block_index hd j
  rw [e,Nat.mul_add] at q
  obtain ⟨l,hl⟩ := dvd
  have kl : k<l := by
    by_contra z
    have a := Nat.mul_le_mul_left d (show l≤k by omega)
    omega
  have u := Nat.mul_le_mul_left d kl
  rw [Nat.mul_succ] at u
  have a : (j-d*k)/d = k := idx (by omega) (by omega)
  refine ⟨j-d*k,by omega,?_⟩
  unfold place
  rw [a]
  omega

theorem regular_short {r s : Row} (m0 : 0<m) (hd : 0<d) (dv : d ∣ m)
    (h : Pair (2*m) r s) (poly : A (2*m) r s*(1+X^d)=Full (2*m)) :
    ∃ a b, Pair m a b := by
  have pl : Placement (2*m) m (runs m d) (place d 0) :=
    block_embedding d 0 hd (fun _ hi => place_ok hd hi)
      (fun _ hj b => place_cover hd dv hj b)
  have agreebits (i : ℕ) (hi : i<2*m) : (runs m d).testBit i=decide (r i=s i) := by
    rw [runs,encoded _ hi]
    simp [regular_bits hd poly i hi]
  obtain ⟨a,b,x,y,z⟩ := descend pl (by omega) r s h.first h.second h.lags agreebits
  exact ⟨a,b,x,y,z⟩

#print axioms regular_short
end
end FourPrimeSearch
