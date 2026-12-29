import RAMListReader
import RAMBinary
import RAMProgram

/-! The complete binary verifier. It reads the five input strings,
rejects a zero field, and checks an arbitrary certificate. The result
and bounds cover all input lengths and every rejection path. -/

namespace PalletLoading.Waste.RAM.Binary

variable {x : Input} {q : Board} {A B a b n : ℕ}

def verify (x : Input) (code : List Bool) : Bool × Trace :=
  let p := unpack x
  let q := p.1
  if Positive q then
    let g := Queue.run q.W q.H q.a q.b q.n code
    (g.1,(p.2.join g.2).addressed)
  else (false,p.2.addressed)

theorem answer (x : Input) (code : List Bool) :
    let q := values x
    (verify x code).1=(if Positive q then Waste.verify q.W q.H q.a q.b q.n code else false) := by
  simp only [verify,unpack_val,Queue.run_eq]
  split <;> simp only [RAM.run_eq]

theorem original_answer (A B a b n : ℕ) (ha : 0<A) (hb : 0<B)
    (hu : 0<a) (hv : 0<b) (hn : 0<n) (code : List Bool) :
    (verify (pack A B a b n) code).1=Waste.verify A B a b n code := by
  have p : Positive (Board.mk A B a b n) := ⟨ha,hb,hu,hv,hn⟩
  simpa only [round_trip,if_pos p] using answer (pack A B a b n) code

theorem sound (x : Input) (code : List Bool) (accepted : (verify x code).1=true) :
    let q := values x
    Positive q ∧ RealPacks q.W q.H q.a q.b q.n := by
  rw [answer] at accepted
  split at accepted
  · rename_i p
    obtain ⟨w,h,u,v,n⟩ := p
    exact ⟨⟨w,h,u,v,n⟩,verify_sound u v n accepted⟩
  · contradiction

def bound (k : ℕ) := cap (rank k)

private theorem monotone {k l : ℕ} (h : k≤l) : bound k≤bound l :=
  cap_mono (rank_mono h)

private theorem lower (k : ℕ) : 8*k+56≤bound k := by
  have z := cap_big (rank k)
  unfold bound rank at *
  omega

private theorem parse_cost (x : Input) (m : ℕ) :
    (unpack x).2.steps≤bound (x.size+m) ∧
    Fits (bound (x.size+m)) (unpack x).2.peak := by
  have big := lower (x.size+m)
  rw [unpack_steps]
  exact ⟨by omega,(unpack_peak x).up (by omega)⟩

private theorem enclose {s t : Trace} {k : ℕ}
    (pt : s.steps≤k) (ph : Fits k s.peak) (other : Account k t) :
    Account (2*k+1) (s.join t).addressed := by
  let v := 2*k+1
  let r := (s.join t).addressed
  have width := other.signed
  have time := other.actions
  have high : r.steps≤4096*(v+1)^2 := by
    change s.steps+t.steps≤_
    have lo : k+1≤v := by
      unfold v
      omega
    nlinarith
  have mags : Fits (32*(k+1)) t.peak :=
    (small_digits _).up (by unfold Trace.bits at width; omega)
  have expected : 32*(k+1)+1≤32*(v+1) := by
    unfold v
    omega
  have size : Fits (32*(k+1)) r.steps := by
    have c := count_fit (k+1)
    have temp : r.steps≤4097*((k+1)*(k+1)) := by
      change s.steps+t.steps≤_
      nlinarith
    exact (((show Fits 13 4097 by decide).times (c.times c)).down temp).up (by omega)
  have peaks : Fits (32*(k+1)) r.peak :=
    max_lt size (Trace.join_bound (ph.up (by omega)) mags)
  have len : r.bits≤32*(v+1) := by
    have le := peaks.length (by omega)
    unfold Trace.bits
    omega
  refine ⟨high,len,?_⟩
  exact (Nat.mul_le_mul high (Nat.pow_le_pow_left len 2)).trans (le_of_eq (by ring))

private theorem finish {s t : Trace} {k : ℕ}
    (pt : s.steps≤bound k) (ph : Fits (bound k) s.peak) (other : Account (bound k) t) :
    Account (cap (400000000000*(k+1))) (s.join t).addressed := by
  have old := enclose pt ph other
  have hi : 2*bound k+1≤cap (400000000000*(k+1)) := by
    unfold bound rank cap
    ring_nf
    omega
  exact ⟨old.actions.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hi _) _)),
    old.signed.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _)),
    old.total.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hi _) _))⟩

theorem account (x : Input) (code : List Bool) :
    Account (cap (400000000000*(x.size+code.length+1))) (verify x code).2 := by
  obtain ⟨steps,peak⟩ := parse_cost x code.length
  unfold verify
  dsimp only
  rw [unpack_val]
  split
  · rename_i pos
    have len := unpack_length pos
    obtain ⟨_,_,hu,hv,hn⟩ := pos
    have old := run_account (A:=(values x).W) (B:=(values x).H) hu hv hn code
    have hi := monotone (Nat.add_le_add_right len code.length)
    rw [Queue.run_eq]
    exact finish steps peak
      ⟨old.actions.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.add_le_add_right hi _) _)),
        old.signed.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _)),
        old.total.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.add_le_add_right hi _) _))⟩
  · let blank : Trace := ⟨0,0⟩
    have idle : Account (bound (x.size+code.length)) blank := by
      refine ⟨Nat.zero_le _,?_,by simp [blank,Trace.charge]⟩
      rw [Trace.bits,digits]
      change (0:ℕ).log2+1+1≤_
      rw [Nat.log2_zero]
      omega
    have g := finish steps peak idle
    simpa only [Trace.addressed,Trace.join,blank,add_zero,max_eq_left (Nat.zero_le _)] using g

def factor := multiplier 400000000000

theorem every_code (x : Input) (code : List Bool) :
    (verify x code).2.charge≤factor*(x.size+code.length+1)^8 :=
  account_polynomial (account x code)

theorem polynomial (ha : 0<A) (hb : 0<B) (hu : 0<a) (hv : 0<b) (hn : 0<n) (C d : ℕ)
    (waste : parameter A B a b n≤C*inputBits A B a b n^d) :
    let L := inputBits A B a b n
    let M := 2332802*C^4*L^(d*4)
    let x := pack A B a b n
    RealPacks A B a b n ↔ ∃ code : List Bool, code.length≤M ∧
      (verify x code).1=true ∧ (verify x code).2.charge≤factor*(L+M+1)^8 := by
  constructor
  · intro fit
    obtain ⟨v,small,ok⟩ := (polynomial_waste hu hv hn C d waste).mp fit
    have cost := every_code (pack A B a b n) v
    rw [pack_length] at cost
    refine ⟨v,small,(original_answer _ _ _ _ _ ha hb hu hv hn v).trans ok,?_⟩
    exact cost.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left small _) _) _))
  · rintro ⟨v,_,ok,_⟩
    exact verify_sound hu hv hn ((original_answer _ _ _ _ _ ha hb hu hv hn v).symm.trans ok)

#print axioms answer
#print axioms original_answer
#print axioms sound
#print axioms account
#print axioms every_code
#print axioms polynomial
end PalletLoading.Waste.RAM.Binary
