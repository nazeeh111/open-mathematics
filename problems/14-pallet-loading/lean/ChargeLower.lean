import ChargeAttempts
import ChargeFamily
import ChargeSix

/-! A degree-six lower bound for every sufficiently large combined
length under the exact same charge used in the upper estimate. -/
namespace PalletLoading.Waste.RAM.Lower
open Binary

variable {x : Input} {v : List Bool} {k : ℕ}

private theorem field_peak (x : Input) : (values x).W≤(unpack x).2.peak := by
  have z := (load_spec x.W).2.2.1
  unfold values unpack
  dsimp only [Trace.join]
  exact z.ge.trans ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))))

private theorem bit_lb (hx : values x=raw k) (v : List Bool) :
    k≤(Binary.verify x v).2.bits := by
  have first : 2^k≤(unpack x).2.peak := by
    have base := field_peak x
    rw [hx] at base
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans base
  let r := (Binary.verify x v).2
  have high : 2^k≤r.peak := by
    unfold r Binary.verify
    dsimp only
    split
    · exact first.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact first.trans (le_max_right _ _)
  have h := small_digits r.peak
  by_contra! bad
  have lt : digits r.peak≤k := (Nat.le_succ _).trans bad.le
  exact Nat.not_lt_of_ge high (h.up lt)

private theorem slot_lb (hx : values x=raw k) (hk : 2≤k)
    (ok : (Binary.verify x v).1=true) :
    32*k^4≤(Binary.verify x v).2.steps := by
  have t := Binary.sound _ _ ok
  have cond := t.1
  have accepted := ok
  unfold Binary.verify at accepted ⊢
  dsimp only at accepted ⊢
  rw [unpack_val,if_pos cond,hx,Queue.run_eq] at accepted ⊢
  obtain ⟨e,c⟩ := same hk
  simp only [RAM.run,front_val,e,c,Trace.join,Trace.addressed] at accepted ⊢
  have fit : (Scan.check k (.search ⟨p k+1,k,k,k+1,k⟩) v).1=true := accepted
  have lower := in_scan (by omega) (by omega) (area k) fit
  have size : 32*k^4≤32*k*(k+1)*(k*(k+1)) := by
    have h := Nat.mul_le_mul_left k (Nat.le_succ k)
    calc
      _ = 32*(k*k)*(k*k) := by ring
      _ ≤ 32*(k*(k+1))*(k*(k+1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
      _ = _ := by ring
  exact size.trans (lower.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))

theorem price (hx : values x=raw k) (hk : 2≤k)
    (ok : (Binary.verify x v).1=true) : 32*k^6≤(Binary.verify x v).2.charge := by
  have s := slot_lb hx hk ok
  have t := bit_lb hx v
  rw [show 32*k^6=32*k^4*k^2 by ring]
  exact Nat.mul_le_mul s (Nat.pow_le_pow_left t 2)

theorem accept (hx : values x=raw k) (hk : 2≤k) :
    ∃ v : List Bool, v.length=4*k ∧ (Binary.verify x v).1=true := by
  have valid : Positive (raw k) := by
    have gp : 0<g k := Nat.pow_pos (by decide : 0<2)
    have pos : 0<k := by omega
    exact ⟨Nat.mul_pos gp (Nat.succ_pos _),Nat.mul_pos gp pos,Nat.mul_pos gp pos,
      Nat.mul_pos gp (Nat.succ_pos _),pos⟩
  obtain ⟨w,len,yes⟩ := Word.complete (by omega) (by omega) (area k) (Lower.pack hk)
  obtain ⟨a,b⟩ := same hk
  refine ⟨wordBits w,?_,?_⟩
  · rw [(bits _).2,len]
    omega
  · rw [Binary.answer]
    rw [hx,if_pos valid,Waste.verify,(bits w).1]
    simp only [a,b,Outcome.read,small]
    exact yes

private theorem short (hk : 2≤k) : k+1<2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

def padded (k r : ℕ) : Input :=
  let q := raw k
  ⟨encode q.W (3*k+r), encode q.H (2*k), encode q.a (2*k), encode q.b (2*k), encode q.n k⟩

private theorem represented (hk : 2≤k) (r : ℕ) : values (padded k r)=raw k := by
  have u : Fits k k := (Nat.lt_succ_self _).trans (short hk)
  have t : Fits k (k+1) := short hk
  have w : Fits (k+k) (p k+1) := (t.times t).down (by unfold p; rw [Nat.add_mul]; omega)
  have scale (h l : ℕ) (f : Fits h l) : Fits (k+h) (g k*l) := by
    unfold Fits at *
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left f (Nat.pow_pos (by decide))
  have W := (scale _ _ w).up (by omega : k+(k+k)≤3*k+r)
  have H := (scale _ _ u).up (by omega : k+k≤2*k)
  have B := (scale _ _ t).up (by omega : k+k≤2*k)
  simp only [values,padded,raw,value_encode W,value_encode H,value_encode B,value_encode u]

theorem combined (J : ℕ) (h : 29≤J) :
    ∃ x : Input, ∃ v : List Bool, x.size+v.length+1=J ∧
      (Binary.verify x v).1=true ∧ 32*J^6≤21^6*(Binary.verify x v).2.charge := by
  let k := (J-1)/14
  let r := J-1-14*k
  have hk : 2≤k := by unfold k; omega
  have hx := represented hk r
  obtain ⟨v,len,ok⟩ := accept hx hk
  refine ⟨padded k r,v,?_,ok,?_⟩
  · simp only [padded,Input.size,length_encode,len]
    unfold r k
    omega
  · have lim : J≤21*k := by unfold k; omega
    calc
      _ ≤ 32*(21*k)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim _)
      _ = 21^6*(32*k^6) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (price hx hk ok)

#print axioms price
#print axioms accept
#print axioms combined
end PalletLoading.Waste.RAM.Lower
