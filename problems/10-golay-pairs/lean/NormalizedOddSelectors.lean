import FromGolay

namespace NormalizedOddSelectors
open Golay GolaySelector FromGolay

private theorem flipCorr (n k : Nat) (x : Row) : corr n k (fun i => -x i) = corr n k x := by
  simp only [corr,Int.neg_mul,Int.mul_neg,Int.neg_neg]

/-- Simultaneous normalization of the constants of the two agreement
selectors, using negation of a row and interchange of the rows. -/
theorem normalize (n : Nat) (hn : 1<n) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) :
    ∃ a b, binary n a ∧ binary n b ∧ complementary n a b ∧
      a 0=b 0 ∧ a 0=b (n-1) := by
  have choose (a b : Row) (ha : binary n a) (hb : binary n b)
      (h : complementary n a b) (h0 : a 0=b 0) :
      ∃ c d, binary n c ∧ binary n d ∧ complementary n c d ∧
        c 0=d 0 ∧ c 0=d (n-1) := by
    by_cases he : a 0=b (n-1)
    · exact ⟨a,b,ha,hb,h,h0,he⟩
    · have hm := (mirror_agreement n hn a b ha hb h 0 (by omega)).mp h0
      simp only [Nat.sub_zero] at hm
      have end_eq : b 0=a (n-1) := by
        rcases ha 0 (by omega) with u|u <;> rcases ha (n-1) (by omega) with v|v <;>
          rcases hb (n-1) (by omega) with w|w <;> omega
      exact ⟨b,a,hb,ha,(fun k hk hkn => by rw [Int.add_comm]; exact h k hk hkn),h0.symm,end_eq⟩
  by_cases h0 : x 0=y 0
  · exact choose x y hx hy hc h0
  · apply choose x (fun i => -y i) hx
    · intro i hi; rcases hy i hi with q|q <;> simp [q]
    · intro k hk hkn; rw [flipCorr]; exact hc k hk hkn
    · rcases hx 0 (by omega) with u|u <;> rcases hy 0 (by omega) with v|v <;> omega

def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => pack f n ||| (if f n then 2^n else 0)

theorem pack_bound (f : Nat → Bool) (n : Nat) : pack f n < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack]
    have h := Nat.two_pow_pos n
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_succ]; omega
    · split <;> rw [Nat.pow_succ] <;> omega

theorem bit_pack (f : Nat → Bool) (n i : Nat) :
    (pack f n).testBit i = (decide (i<n) && f i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_or,ih]
    by_cases he : i=n
    · subst i; cases v : f n <;> simp [v,Nat.testBit_two_pow]
    · cases v : f n <;> simp [v,Nat.testBit_two_pow,Ne.symm he,show (i<n+1)↔(i<n) by omega]

def mask (n : Nat) (x y : Row) := pack (fun i => decide (x i=y i)) n

theorem agree_mask (n : Nat) (x y : Row) :
    (mask n x y).testBit = agree n x y := by
  funext i
  by_cases hi : i<n <;> by_cases he : x i=y i <;> simp [mask,bit_pack,agree,hi,he]

private theorem mirrorMask (n : Nat) (hn : 1<n) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) (i : Nat) (hi : i<n) :
    (mask n x y).testBit i = !(mask n x y).testBit (n-1-i) := by
  have hj : n-1-i<n := by omega
  have hm := mirror_agreement n hn x y hx hy hc i hi
  by_cases he : x i=y i <;> simp_all [mask,bit_pack]

def fold (p s : Nat) := (s ^^^ (s>>>p)) % (2^p)

private theorem fold_bit (p s i : Nat) (hi : i<p) :
    (fold p s).testBit i = (s.testBit i ^^ s.testBit (p+i)) := by
  simp only [fold,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_shiftRight,
    decide_eq_true hi,Bool.true_and]

theorem fold_mirror (p s : Nat) (hm : ∀ i, i<2*p → s.testBit i = !s.testBit (2*p-1-i))
    (i : Nat) (hi : i<p) :
    (fold p s).testBit i = (fold p s).testBit (p-1-i) := by
  rw [fold_bit _ _ _ hi,fold_bit _ _ _ (by omega)]
  have a := hm i (by omega)
  have b := hm (p+i) (by omega)
  rw [show 2*p-1-i=p+(p-1-i) by omega] at a
  rw [show 2*p-1-(p+i)=p-1-i by omega] at b
  rw [a,b]; cases s.testBit (p-1-i) <;> cases s.testBit (p+(p-1-i)) <;> rfl

theorem fold_center (p s : Nat) (hp : p%2=1)
    (hm : ∀ i, i<2*p → s.testBit i= !s.testBit (2*p-1-i)) :
    (fold p s).testBit (p/2)=true := by
  rw [fold_bit _ _ _ (by omega)]
  have a:=hm (p/2) (by omega)
  rw [show 2*p-1-p/2=p+p/2 by omega] at a
  rw [a]; cases s.testBit (p+p/2) <;> rfl

structure Data (p s t : Nat) : Prop where
  s_bound : s<2^(2*p)
  t_bound : t<2^(2*p)
  s_first : s.testBit 0=true
  t_first : t.testBit 0=true
  s_mirror : ∀ i, i<2*p → s.testBit i= !s.testBit (2*p-1-i)
  t_mirror : ∀ i, i<2*p → t.testBit i= !t.testBit (2*p-1-i)
  eqn : ∀ k, (mul s.testBit t.testBit k ^^ mul (unitRow (2*p)) (fun i => s.testBit i && t.testBit i) k) =
    decide (k=2*p-1)

/-- A pair at twice an odd half-length gives normalized binary rows and
bounded numerical masks satisfying every coefficient of the polynomial equation. -/
theorem from_binary (p : Nat) (hp : p%2=1) (x y : Row)
    (hx : binary (2*p) x) (hy : binary (2*p) y) (hc : complementary (2*p) x y) :
    ∃ a b s t, binary (2*p) a ∧ binary (2*p) b ∧ complementary (2*p) a b ∧
    (∀ i, i<2*p → s.testBit i=decide (a i=b i)) ∧
    (∀ i, i<2*p → t.testBit i=decide (a i=b (2*p-1-i))) ∧ Data p s t := by
  let n:=2*p
  have hn : 1<n := by dsimp [n]; omega
  obtain ⟨a,b,ha,hb,hc',h0,h1⟩:=normalize n hn x y hx hy hc
  let r:=reflect n b
  have reflEq (i : Nat) (hi : i<n) : r i=b (n-1-i) := by
    simp [r,reflect,intReverse,show i≤n-1 by omega]
  have hr : binary n r := fun i hi => by rw [reflEq i hi]; exact hb _ (by omega)
  have hc'' : complementary n a r := fun k hk hkn => by
    change corr n k a + corr n k (reflect n b)=0
    rw [corr_reflect]; exact hc' k hk hkn
  refine ⟨a,b,mask n a b,mask n a r,ha,hb,hc',?_,?_,?_⟩
  · intro i hi; simp [mask,bit_pack,hi,n]
  · intro i hi; simp [mask,bit_pack,hi,n,reflEq i hi]
  · refine ⟨pack_bound ..,pack_bound ..,?_,?_,mirrorMask n hn a b ha hb hc',
      mirrorMask n hn a r ha hr hc'',?_⟩
    · rw [mask,bit_pack]; simp [show 0<n by omega,h0]
    · rw [mask,bit_pack]; simp [show 0<n by omega,reflEq 0 (by omega),h1]
    · intro k
      rw [agree_mask,agree_mask]
      have z:=FromGolay.from_golay n hn a b ha hb hc' k
      have oddP : parity ((n/2:Nat):Int)=true := by
        simp only [parity,decide_eq_true_eq]; dsimp [n]; omega
      change (mul (agree n a b) (agree n a (reflect n b)) k ^^
        mul (unitRow n) (fun i => agree n a b i && agree n a (reflect n b) i) k) =
        decide (k=n-1)
      split at z
      next he => simpa only [oddP,decide_eq_true he] using z
      next he => simpa only [decide_eq_false he] using z

#print axioms from_binary
#print axioms fold_mirror
#print axioms fold_center
end NormalizedOddSelectors
