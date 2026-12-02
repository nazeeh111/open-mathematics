import MajoritySigns

namespace PackedParity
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

private def lane (m : Nat) := (m &&& 0x8421084210842108421084210842108421) % 31
private def pop (m : Nat) :=
  lane m + lane (m>>>1) + lane (m>>>2) + lane (m>>>3) + lane (m>>>4)

private theorem pop_ok (m : Nat) : pop m = count m 140 := by
  have h (x : Nat) : lane x = stripe x 28 := stripe_ok x 28 (by decide)
  simpa only [pop,h] using stripes_count m 28

def lag (u v k : Nat) : Nat :=
  let a := starts u k (136-k)
  let b := starts v k (136-k)
  let m := a ^^^ b
  let n := pop a + pop b
  m ^^^ (m <<< k) ^^^ (if n/2%2=1 then 2^136 else 0)

private theorem lag_ok (u v k : Nat) :
    lag u v k = packed 136 u v [k] := by
  have hu := edge_summary u k (136-k)
  have hv := edge_summary v k (136-k)
  dsimp only at hu hv
  have au := clipped_count (u &&& (u >>> k)) (136-k) 140 (by omega)
  have av := clipped_count (v &&& (v >>> k)) (136-k) 140 (by omega)
  change count (starts u k (136-k)) 140 = _ at au
  change count (starts v k (136-k)) 140 = _ at av
  change lag u v k = (key (lagEdges 136 u v k) ^^^
    (if (lagEdges 136 u v k).length/2%2=1 then 2^136 else 0)) ^^^ 0
  simp only [lag,lagEdges,List.length_append,key_append,hu.1,hu.2,hv.1,hv.2,
    pop_ok,au,av,Nat.shiftLeft_xor_distrib,Nat.xor_zero]
  ac_rfl

def combine (u v : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => lag u v k ^^^ combine u v ks

private theorem combine_ok (u v : Nat) (ks : List Nat) :
    combine u v ks = packed 136 u v ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [combine,lag_ok,ih]
    change (_ ^^^ 0) ^^^ _ = _
    rw [Nat.xor_zero]
    rfl

def check (s t : Nat) (ks : List Nat) : Bool :=
  ks.all (fun k => decide (0<k ∧ k<136)) &&
    decide (combine (s ^^^ (s &&& t)) (s &&& t) ks = 2^136)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem excludes (s t : Nat) (ks : List Nat) (hc : check s t ks = true) :
    MajoritySigns.Excluded 136 s t := by
  intro x y hx hy hs ht
  apply sparse_transfer 136 (by decide) s t _ x y hx hy hs ht
  intro bits comp
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,combine_ok] at hc
  have h := packed_valid _ _ _ _ bits hc.1 comp
  have hd := affine_disagree 136 0 0 (by decide) (by decide) bits
  rw [hc.2] at h
  have truth : affineVal 136 bits (2^136) = true := by
    simpa only [Nat.xor_self,Nat.zero_xor,Bool.xor_self,Bool.not_false] using hd
  exact Bool.noConfusion (h.symm.trans truth)

#print axioms excludes
end PackedParity

/-- The fast lag row equals the affine row computed directly from all edges. -/
theorem PackedParity.single_lag_eq (u v k : Nat) :
    PackedParity.lag u v k = QuadraticSigns.packed 136 u v [k] :=
  PackedParity.lag_ok u v k
