import SupportArea

/-! One natural number encodes the entire two-probe rejection
certificate. Each probe uses three positive fields and one selection
bit. The input determines the radix. The checker calls the existing
interval verifier on the two decoded probes. -/

namespace PalletLoading.Support.Code

variable {W H a b n N c i j m z w d : ℕ}

/-- Each of the three digits represents a positive integer by adding
one. The most significant bit selects the side sent to the unit. -/
def unpack (N c : ℕ) : Probe :=
  let m := c%N+1
  let z := c/N%N+1
  let w := c/N/N%N+1
  if c/N/N/N=0 then ⟨m,z,m,w,m⟩ else ⟨z,m,w,m,m⟩

def base (N : ℕ) : ℕ := 2*N^3

/-- The board and tile dimensions specify all field boundaries. -/
def check (W H a b n c : ℕ) : Bool :=
  let N := fieldLimit W H a b
  let T := base N
  decide (c<T*T) && verify W H a b n (unpack N (c%T)) (unpack N (c/T))

private theorem digit (lo : i<N) (hi : j<d) : i+N*j<N*d := by
  have t := Nat.mul_le_mul_left N hi
  rw [Nat.mul_succ] at t
  omega

private theorem div (lo : i<N) (j : ℕ) : (i+N*j)/N=j := by
  rw [Nat.add_mul_div_left _ _ (show 0<N by omega),Nat.div_eq_of_lt lo,zero_add]

private theorem rem (lo : i<N) (j : ℕ) : (i+N*j)%N=i := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]

private theorem digits (hm : 0<m) (hz : 0<z) (hw : 0<w) (sm : m≤N) (sz : z≤N) (sw : w≤N)
    (bit : d<2) :
    ∃ c, c<base N ∧ unpack N c = if d=0 then ⟨m,z,m,w,m⟩ else ⟨z,m,w,m,m⟩ := by
  have i : m-1<N := by omega
  have j : z-1<N := by omega
  have k : w-1<N := by omega
  refine ⟨m-1+N*(z-1+N*(w-1+N*d)),?_,?_⟩
  · exact (digit i (digit j (digit k bit))).trans_eq (by unfold base; ring)
  · simp only [unpack,div i,rem i,div j,rem j,div k,rem k,Nat.sub_add_cancel hm,
      Nat.sub_add_cancel hz,Nat.sub_add_cancel hw]

/-- Every permitted probe has a code. If both choices of the unit
are possible, either representation is allowed. -/
theorem represent (p : Probe) (pos : p.Positive) (norm : p.Normal) (size : p.Short N) :
    ∃ c, c<base N ∧ unpack N c=p := by
  obtain ⟨u,v,r,s,m⟩ := p
  change 0<u ∧ 0<v ∧ 0<r ∧ 0<s ∧ 0<m at pos
  change (u=m ∧ r=m) ∨ (v=m ∧ s=m) at norm
  change u≤N ∧ v≤N ∧ r≤N ∧ s≤N ∧ m≤N at size
  obtain ⟨hu,hv,hr,hs,hm⟩ := pos
  obtain ⟨su,sv,sr,ss,sm⟩ := size
  rcases norm with ⟨e,f⟩|⟨e,f⟩
  · subst u r
    simpa using digits hm hv hs sm sv ss (by decide : 0<2)
  · subst v s
    simpa using digits hm hu hr sm su sr (by decide : 1<2)

theorem sound (h : check W H a b n c=true) : ¬RealPacks W H a b n := by
  simp only [check,Bool.and_eq_true] at h
  exact verify_sound h.2

/-- This is completeness for rejection by the whole simultaneous
modular family. The known gap on 24 by 22 still applies. -/
theorem check_iff (ha : 0<a) (hb : 0<b) :
    (∃ c, check W H a b n c=true) ↔ ¬∃ k l, k+l=n ∧ Compatible W H a b k l := by
  constructor
  · rintro ⟨c,h⟩
    simp only [check,Bool.and_eq_true] at h
    exact (verify_iff ha hb).mp ⟨_,_,h.2⟩
  intro none
  obtain ⟨p,q,hp,hq,np,nq,sp,sq,yes⟩ := (area_pair_iff ha hb).mpr none
  obtain ⟨i,hi,pi⟩ := represent p hp np sp
  obtain ⟨j,hj,qj⟩ := represent q hq nq sq
  refine ⟨i+base (fieldLimit W H a b)*j,?_⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨digit hi hj,?_⟩
  rw [rem hi,div hi,pi,qj]
  exact yes

theorem limit (h : check W H a b n c=true) :
    c<4*(fieldLimit W H a b)^6 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.trans_eq (by unfold base; ring)

def bitCount (W H : ℕ) := 2+6*((W*H+1).log2+1)

/-- One natural certificate bounded by two bits for the side choices
and six times the number of binary digits of area plus one. -/
theorem bits (h : check W H a b n c=true) : c<2^(bitCount W H) := by
  let U := W*H+1
  have pos : 0<U := Nat.succ_pos _
  have lim : U<2^(U.log2+1) := (Nat.log2_lt pos.ne').mp (Nat.lt_succ_self _)
  have bound : fieldLimit W H a b≤U := by unfold fieldLimit U; split <;> omega
  calc
    _ < 4*(fieldLimit W H a b)^6 := limit h
    _ ≤ 2^2*(2^(U.log2+1))^6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left
      (bound.trans lim.le) _)
    _ = 2^(bitCount W H) := by
      rw [← pow_mul,Nat.mul_comm (U.log2+1) 6,← pow_add]
      rfl

#print axioms represent
#print axioms sound
#print axioms check_iff
#print axioms limit
#print axioms bits
end PalletLoading.Support.Code
