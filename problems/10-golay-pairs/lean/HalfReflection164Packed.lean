-- Adapted from GenericPacked.lean, using two chunks for the case n ≤ 300.
import MajoritySigns

namespace HalfReflection164Packed
open SignParity QuadraticSigns

def count (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => count m i + (if m.testBit i then 1 else 0)

private theorem count_split (m a b : Nat) :
    count m (a+b) = count m a + count (m >>> a) b := by
  induction b with
  | zero => simp [count]
  | succ b ih =>
    change count m (a+b) + _ = _
    rw [ih]
    simp [count,Nat.testBit_shiftRight,Nat.add_assoc]

private theorem clipped_count (m w b : Nat) (h : w≤b) :
    count (m % 2^w) b = count m w := by
  suffices all : ∀ z, count (m % 2^w) z = count m (min z w) by
    simpa [Nat.min_eq_right h] using all b
  intro z
  induction z with
  | zero => simp [count]
  | succ z ih =>
    by_cases hz : z<w
    · simp [count,ih,Nat.testBit_mod_two_pow,hz,Nat.min_eq_left (Nat.le_of_lt hz),
        Nat.min_eq_left (show z+1≤w by omega)]
    · simp [count,ih,Nat.testBit_mod_two_pow,hz,Nat.min_eq_right (show w≤z by omega),
        Nat.min_eq_right (show w≤z+1 by omega)]

private def starts (m k w : Nat) := (m &&& (m >>> k)) % 2^w

private theorem start_succ (m k w : Nat) :
    starts m k (w+1) = starts m k w ^^^
      (if m.testBit w && m.testBit (w+k) then 2^w else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<w
  · cases ht : m.testBit w && m.testBit (w+k) <;>
      simp [starts,hi,show i<w+1 by omega,ht,Nat.testBit_two_pow,show w≠i by omega]
  · by_cases he : i=w
    · subst i
      cases ha : m.testBit w <;> cases hb : m.testBit (w+k) <;>
        simp [starts,ha,hb,Nat.add_comm k w,Nat.testBit_two_pow]
    · cases ht : m.testBit w && m.testBit (w+k) <;>
        simp [starts,hi,show ¬i<w+1 by omega,ht,Nat.testBit_two_pow,Ne.symm he]

private theorem key_append (a b : List Edge) : key (a++b) = key a ^^^ key b := by
  induction a with
  | nil => simp [key]
  | cons e a ih =>
    obtain ⟨i,j⟩ := e
    simp [key,ih,Nat.xor_assoc]

private theorem edge_summary (m k w : Nat) :
    let es := edges m 0 k (List.range w)
    let a := starts m k w
    key es = a ^^^ (a <<< k) ∧ es.length = count (m &&& (m >>> k)) w := by
  induction w with
  | zero => simp [edges, starts, key,count,Nat.mod_one,Nat.shiftLeft_eq]
  | succ w ih =>
    dsimp only at ih ⊢
    let es := edges m 0 k (List.range w)
    have app : edges m 0 k (List.range (w+1)) = es ++
        (if m.testBit w && m.testBit (w+k) then [(w,w+k)] else []) := by
      cases ha : m.testBit w <;> cases hb : m.testBit (w+k) <;> simp [es,edges,List.range_succ,ha,hb]
    rw [app,key_append, List.length_append, start_succ,Nat.shiftLeft_xor_distrib]
    change key es = _ ∧ es.length = _ at ih
    rw [ih.1,ih.2]
    cases h : m.testBit w && m.testBit (w+k) <;>
      simp [h,key,count,Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_comm k w,
        Nat.shiftLeft_eq,Nat.pow_add,Nat.xor_assoc,Nat.xor_comm] <;> ac_rfl

private def mask : Nat → Nat
  | 0 => 0
  | j+1 => 32 * mask j + 1

private def stripe (m : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => m%2 + stripe (m >>> 5) j

private theorem stripe_le (m j : Nat) : stripe m j ≤ j := by
  induction j generalizing m with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    have h := ih (m >>> 5)
    rw [stripe]
    omega

private theorem split_stripe (m j : Nat) :
    m &&& mask (j+1) = 32*((m >>> 5) &&& mask j) + m%2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [mask,Nat.testBit_and]
  rw [show 32=2^5 by decide,
    Nat.testBit_two_pow_mul_add _ (i:=5) (by decide : 1 < 2^5),
    Nat.testBit_two_pow_mul_add _ (i:=5) (by omega : m%2 < 2^5)]
  by_cases hi : i<5
  · by_cases he : i=0
    · subst i; simp [Nat.testBit_zero]
    · rw [if_pos hi,if_pos hi,show 1=2^0 by decide,Nat.testBit_two_pow]
      have hm : m%2=0 ∨ m%2=1 := by omega
      rcases hm with h | h
      · simp [h,Ne.symm he]
      · rw [h,show 1=2^0 by decide,Nat.testBit_two_pow]; simp [Ne.symm he]
  · simp [hi,Nat.testBit_and,Nat.testBit_shiftRight,show 5+(i-5)=i by omega]

private theorem stripe_ok (m j : Nat) (hj : j<31) : (m &&& mask j)%31 = stripe m j := by
  induction j generalizing m with
  | zero => simp [stripe,mask]
  | succ j ih =>
    rw [split_stripe,stripe]
    have h := ih (m >>> 5) (by omega)
    have b := stripe_le (m >>> 5) j
    omega

private theorem lowFive (m : Nat) :
    count m 5 = m%2 + (m>>>1)%2 + (m>>>2)%2 + (m>>>3)%2 + (m>>>4)%2 := by
  have digit (i : Nat) : (if m.testBit i then 1 else 0) = (m>>>i)%2 := by
    have h : (m>>>i).testBit 0 = m.testBit i := by simp only [Nat.testBit_shiftRight,Nat.add_zero]
    rw [Nat.testBit_zero] at h
    rw [←h]
    by_cases he : (m>>>i)%2=1
    · rw [he]; rfl
    · have hz : (m>>>i)%2=0 := by omega
      rw [hz]; rfl
  simp only [count,digit,Nat.shiftRight_zero,Nat.zero_add]

private theorem stripes_count (m j : Nat) :
    stripe m j + stripe (m>>>1) j + stripe (m>>>2) j + stripe (m>>>3) j +
      stripe (m>>>4) j = count m (5*j) := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (5*j),count_split,lowFive]
    have h := ih (m>>>5)
    simp only [← Nat.shiftRight_add] at h
    simp only [stripe,← Nat.shiftRight_add]
    simp only [Nat.reduceAdd] at h ⊢
    omega

private def lane (m : Nat) := (m &&& 0x2108421084210842108421084210842108421) % 31
private def pop (m : Nat) :=
  lane m + lane (m>>>1) + lane (m>>>2) + lane (m>>>3) + lane (m>>>4)

private theorem pop_ok (m : Nat) : pop m = count m 150 := by
  have h (x : Nat) : lane x = stripe x 30 := stripe_ok x 30 (by decide)
  simpa only [pop,h] using stripes_count m 30

-- The 150-bit lane counter is reused on the low and high chunks, so
-- even the shortest lags at length 164 avoid coefficient-by-coefficient counting.
private def clippedPop (m w : Nat) :=
  if w ≤ 150 then pop m else pop m + pop (m >>> 150)

private theorem popStarts (m k w : Nat) (hw : w ≤ 300) :
    clippedPop (starts m k w) w = count (m &&& (m >>> k)) w := by
  by_cases h : w ≤ 150
  · rw [clippedPop, if_pos h, pop_ok]
    exact clipped_count _ _ _ h
  · rw [clippedPop, if_neg h, pop_ok, pop_ok, ← count_split]
    exact clipped_count _ _ _ (by omega)

def lag (n u v k : Nat) : Nat :=
  let a := starts u k (n-k)
  let b := starts v k (n-k)
  let m := a ^^^ b
  let size := clippedPop a (n-k) + clippedPop b (n-k)
  m ^^^ (m <<< k) ^^^ (if size/2%2=1 then 2^n else 0)

theorem lag_ok (n u v k : Nat) (hn : n ≤ 300) :
    lag n u v k = packed n u v [k] := by
  have hu := edge_summary u k (n-k)
  have hv := edge_summary v k (n-k)
  dsimp only at hu hv
  change lag n u v k = (key (lagEdges n u v k) ^^^
    (if (lagEdges n u v k).length/2%2=1 then 2^n else 0)) ^^^ 0
  simp only [lag,lagEdges,List.length_append,key_append,hu.1,hu.2,hv.1,hv.2,
    popStarts _ _ _ (show n-k ≤ 300 by omega),Nat.shiftLeft_xor_distrib,Nat.xor_zero]
  ac_rfl

def combine (n u v : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => lag n u v k ^^^ combine n u v ks

private theorem combine_ok (n u v : Nat) (ks : List Nat) (hn : n ≤ 300) :
    combine n u v ks = packed n u v ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [combine,lag_ok _ _ _ _ hn,ih]
    change (_ ^^^ 0) ^^^ _ = _
    rw [Nat.xor_zero]
    rfl

def check (n s t : Nat) (ks : List Nat) : Bool :=
  ks.all (fun k => decide (0<k ∧ k<n)) &&
    decide (combine n (s ^^^ (s &&& t)) (s &&& t) ks = 2^n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem excludes (n : Nat) (hn : 1<n) (hw : n ≤ 300) (s t : Nat) (ks : List Nat) (hc : check n s t ks = true) :
    MajoritySigns.Excluded n s t := by
  intro x y hx hy hs ht
  apply sparse_transfer n hn s t _ x y hx hy hs ht
  intro bits comp
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,combine_ok _ _ _ _ hw] at hc
  have h := packed_valid _ _ _ _ bits hc.1 comp
  have hd := affine_disagree n 0 0 (by omega) (by omega) bits
  rw [hc.2] at h
  have truth : affineVal n bits (2^n) = true := by
    simpa only [Nat.xor_self,Nat.zero_xor,Bool.xor_self,Bool.not_false] using hd
  exact Bool.noConfusion (h.symm.trans truth)

#print axioms excludes
end HalfReflection164Packed
