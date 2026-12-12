import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer form of the rounding criterion for centered run boundaries.
The set of slopes is an intersection of intervals. The one-step theorem
applies to a tight endpoint of the old intersection, in either orientation.
The converse uses the scaled rounding errors to compare arbitrary windows. -/
namespace RoundedBoundaries

set_option maxHeartbeats 1400000

def Windows (s : ℤ → ℤ) (n : ℤ) : Prop :=
  ∀ a b c d : ℤ, -n ≤ a → a < b → b ≤ n → -n < c → c < d → d < n →
    b-a = d-c → (b-a)%2 = 1 → s b - s a ≤ s d - s c + 1

def err (s : ℤ → ℤ) (l q i : ℤ) := 2*l*s i - q*i

theorem parity (s : ℤ → ℤ) (l q i : ℤ) (odd : q%2=1) : err s l q i % 2 = i%2 := by
  unfold err
  have h : (q*i)%2 = i%2 := by
    rw [Int.mul_emod,odd,one_mul,Int.emod_emod]
  rw [mul_assoc]
  omega

private theorem pick (s : ℤ → ℤ) (l q n : ℤ) (hl : 0<l) (hn : l<n)
    (cop : IsCoprime q (2*l))
    (near : ∀ i, -n<i → i<n → -l ≤ err s l q i ∧ err s l q i ≤ l) :
    ∃ t, 1-l ≤ t ∧ t ≤ l ∧ err s l q t = 1-l := by
  obtain ⟨u,v,bez⟩ := cop
  let z := u*(l-1)+(l-1)
  let k := z / (2*l)
  let t := z % (2*l) - (l-1)
  have ll : 0<2*l := by omega
  have lt := Int.emod_lt_of_pos z ll
  have nn := Int.emod_nonneg z (by omega : 2*l ≠ 0)
  have ht : 1-l ≤ t ∧ t ≤ l := by unfold t; omega
  have h := near t (by omega) (by omega)
  have et : t = u*(l-1)-2*l*k := by
    unfold t k
    have eq := Int.emod_add_ediv z (2*l)
    change z%(2*l) + 2*l*(z/(2*l)) = u*(l-1)+(l-1) at eq
    omega
  let w := s t + v*(l-1)+q*k
  have eq : err s l q t = 1-l + 2*l*w := by
    unfold err w
    conv_lhs => rhs; rhs; rw [et]
    calc
      _ = -(u*q+v*(2*l))*(l-1) + 2*l*(s t+v*(l-1)+q*k) := by ring
      _ = _ := by rw [bez]; ring
  have wz : w=0 := by
    rcases lt_trichotomy w 0 with ha|ha|ha
    · have a := mul_le_mul_of_nonneg_left (show w ≤ -1 by omega) ll.le
      nlinarith
    · exact ha
    · have a := mul_le_mul_of_nonneg_left (show 1 ≤ w by omega) ll.le
      nlinarith
  exact ⟨t,ht.1,ht.2,by rw [eq,wz];ring⟩

/-- If earlier positions fit the reduced upper endpoint q/(2l), then
a new right-hand boundary cannot exceed its allowed upper error. -/
theorem extend (s : ℤ → ℤ) (l q n j : ℤ) (hl : 0<l) (odd : q%2=1)
    (cop : IsCoprime q (2*l)) (hj : l≤j) (jn : j<n)
    (old : ∀ i, -n<i → i<n → -l ≤ err s l q i ∧ err s l q i ≤ l)
    (tight : err s l q j = -l) (win : Windows s n) :
    err s l q n ≤ l := by
  by_contra bad
  have choice : ∃ t, 1-j ≤ t ∧ t ≤ j ∧ (n-t)%2=1 ∧ err s l q n - err s l q t > 2*l := by
    by_cases h : (n-j)%2=1
    · exact ⟨j,by omega,le_rfl,h,by omega⟩
    obtain ⟨t,h₁,h₂,ht⟩ := pick s l q n hl (by omega) cop old
    have pn := parity s l q n odd
    have pt := parity s l q t odd
    have pj := parity s l q j odd
    exact ⟨t,by omega,by omega,by omega,by omega⟩
  obtain ⟨t,lt,gt,po,dis⟩ := choice
  let a := j+t-n
  have ha : -n<a ∧ a<n ∧ a<j := by unfold a; omega
  have small := old a ha.1 ha.2.1
  have w := win t n a j (by omega) (by omega) le_rfl ha.1 ha.2.2 jn (by unfold a;omega) po
  have scale := mul_le_mul_of_nonneg_left w (by omega : 0≤2*l)
  have large : err s l q n - err s l q t - (err s l q j - err s l q a) > 2*l := by omega
  unfold err at large
  have id : q*a = q*j+q*t-q*n := by unfold a; ring
  linarith

/-- Reversing the sign gives the lower-endpoint version on the interior. -/
theorem negate_windows (s : ℤ → ℤ) {n k : ℤ} (lt : n<k) (win : Windows s k) :
    Windows (fun i => -s i) n := by
  intro a b c d aa ab bb cc cd dd lens odd
  have w := win c d a b (by omega) cd (by omega) (by omega) ab (by omega)
    lens.symm (by omega)
  dsimp only
  omega

/-- Rounded positions, allowing the two exterior boundaries to move
inwards, imply the full one-sided comparison for every odd window. -/
theorem rounded_windows (s : ℤ → ℤ) (l q n : ℤ) (hl : 0<l) (odd : q%2=1)
    (low : ∀ i, -n≤i → i<n → -l ≤ err s l q i)
    (high : ∀ i, -n<i → i≤n → err s l q i ≤ l) : Windows s n := by
  intro a b c d aa ab bb cc cd dd lens od
  have la := low a aa (by omega)
  have hb := high b (by omega) bb
  have hc := high c cc (by omega)
  have ld := low d (by omega) dd
  have pc := parity s l q c odd
  have pd := parity s l q d odd
  have e : err s l q b - err s l q a - (err s l q d - err s l q c) < 4*l := by omega
  have m := congrArg (fun z : ℤ => q*z) lens
  dsimp only at m
  rw [mul_sub,mul_sub] at m
  unfold err at e
  by_contra bad
  have w : s d-s c+2 ≤ s b-s a := by omega
  have scale := mul_le_mul_of_nonneg_left w (by omega : 0≤2*l)
  linarith


private def Fits (s : ℤ → ℤ) (n : ℤ) : Prop :=
  ∀ i j, 0<i → i≤n → 0<j → j≤n → (2*s i-1)*j ≤ (2*s j+1)*i

private theorem minIndex (s : ℤ → ℤ) (n : ℕ) :
    ∃ j : ℤ, 0<j ∧ j≤(n:ℤ)+1 ∧
      ∀ i : ℤ, 0<i → i≤(n:ℤ)+1 → (2*s j+1)*i ≤ (2*s i+1)*j := by
  induction n with
  | zero =>
    refine ⟨1,by omega,by omega,?_⟩
    intro i a b
    have : i=1 := by omega
    rw [this]
  | succ n ih =>
    obtain ⟨j,jp,jb,old⟩ := ih
    let k := ((n+1 : ℕ) : ℤ)+1
    by_cases h : (2*s j+1)*k ≤ (2*s k+1)*j
    · refine ⟨j,jp,by omega,?_⟩
      intro i a b
      by_cases e : i=k
      · rw [e]; exact h
      · exact old i a (by unfold k at e; omega)
    · refine ⟨k,by unfold k;omega,le_rfl,?_⟩
      intro i a b
      by_cases e : i=k
      · rw [e]
      · have cmp := old i a (by unfold k at e; omega)
        have h1 := mul_le_mul_of_nonneg_right (le_of_not_ge h) a.le
        have h2 := mul_le_mul_of_nonneg_right cmp (by unfold k; omega : 0≤k)
        apply le_of_mul_le_mul_right _ jp
        linarith

private theorem endpoint (s : ℤ → ℤ) (j : ℤ) (jp : 0<j) :
    ∃ l q : ℤ, 0<l ∧ l≤j ∧ q%2=1 ∧ IsCoprime q (2*l) ∧
      q*j = (2*s j+1)*l := by
  let a := 2*s j+1
  let g : ℤ := Int.gcd a (2*j)
  have pg : 0<g := by
    have e := Int.gcd_pos_of_ne_zero_right a (show 2*j≠0 by omega)
    unfold g
    omega
  have da : g ∣ a := Int.gcd_dvd_left
  have db : g ∣ 2*j := Int.gcd_dvd_right
  obtain ⟨q,he⟩ := da
  obtain ⟨b,hb⟩ := db
  have ev : (g*q)%2=1 := by rw [← he]; unfold a; omega
  rw [Int.mul_emod] at ev
  have og : g%2=1 := by
    by_contra no
    have z : g%2=0 := by omega
    rw [z,zero_mul] at ev
    omega
  rw [og,one_mul,Int.emod_emod] at ev
  have be : (g*b)%2=0 := by rw [← hb]; omega
  rw [Int.mul_emod,og,one_mul,Int.emod_emod] at be
  let l := b/2
  have bl : b=2*l := by unfold l;omega
  have eq : j=g*l := by rw [bl] at hb; linarith
  have pl : 0<l := by
    by_contra low
    have h := mul_nonpos_of_nonneg_of_nonpos pg.le (le_of_not_gt low)
    omega
  have lj : l≤j := by
    have h := mul_le_mul_of_nonneg_right (show 1≤g by omega) pl.le
    linarith
  refine ⟨l,q,pl,lj,ev,?_,?_⟩
  · obtain ⟨u,v,bez⟩ : ∃ u v : ℤ, g = a*u + (2*j)*v :=
      ⟨_,_,Int.gcd_eq_gcd_ab a (2*j)⟩
    refine ⟨u,v,mul_left_cancel₀ pg.ne' ?_⟩
    rw [he,hb,bl] at bez
    linarith
  · change q*j=a*l
    rw [he,eq]
    ring

private theorem pickTop (s : ℤ → ℤ) (n : ℤ) (pn : 0<n)
    (mirror : ∀ i, s (-i) = -s i) (fits : Fits s n) (win : Windows s (n+1)) :
    ∃ l q, 0<l ∧ q%2=1 ∧ IsCoprime q (2*l) ∧
      (∀ i, -(n+1)<i → i<n+1 → -l ≤ err s l q i ∧ err s l q i ≤ l) ∧
      err s l q (n+1) ≤ l := by
  obtain ⟨j,jp,jb,minj⟩ := minIndex s (n-1).toNat
  have jn : j≤n := by omega
  obtain ⟨l,q,pl,lj,oq,cop,e⟩ := endpoint s j jp
  have pos (i : ℤ) (hi : 0<i) (ib : i≤n) : -l ≤ err s l q i ∧ err s l q i ≤ l := by
    have lo := mul_le_mul_of_nonneg_right (minj i hi (by omega)) pl.le
    have up := mul_le_mul_of_nonneg_right (fits i j hi ib jp jn) pl.le
    have eq := congrArg (fun v => v*i) e
    dsimp only at eq
    unfold err
    constructor
    · apply le_of_mul_le_mul_right _ jp
      linarith
    · apply le_of_mul_le_mul_right _ jp
      linarith
  have old (i : ℤ) (il : -(n+1)<i) (ir : i<n+1) :
      -l ≤ err s l q i ∧ err s l q i ≤ l := by
    rcases lt_trichotomy i 0 with neg|z|p
    · have hi := pos (-i) (by omega) (by omega)
      have h : err s l q (-i) = -err s l q i := by unfold err;rw [mirror]; ring
      omega
    · have e0 := mirror 0
      rw [neg_zero] at e0
      have s0 : s 0=0 := by omega
      simp only [err,z,s0,mul_zero,sub_zero]
      omega
    · exact pos i p (by omega)
  have tight : err s l q j = -l := by unfold err; linarith
  exact ⟨l,q,pl,oq,cop,old,extend s l q _ j pl oq cop lj (by omega) old tight win⟩

private theorem lastAgainst (s : ℤ → ℤ) (n : ℤ) (pn : 0<n)
    (mirror : ∀ i, s (-i) = -s i) (fits : Fits s n) (win : Windows s (n+1))
    (j : ℤ) (jp : 0<j) (jb : j≤n) :
    (2*s (n+1)-1)*j ≤ (2*s j+1)*(n+1) := by
  obtain ⟨l,q,pl,_,_,old,last⟩ := pickTop s n pn mirror fits win
  have lo := (old j (by omega) (by omega)).1
  unfold err at last lo
  have u := mul_le_mul_of_nonneg_right last jp.le
  have v := mul_le_mul_of_nonneg_right lo (show 0≤n+1 by omega)
  apply le_of_mul_le_mul_right _ pl
  linarith

private theorem internalFits (s : ℤ → ℤ) (k : ℤ)
    (mirror : ∀ i, s (-i) = -s i) (win : Windows s k)
    (n : ℕ) (lt : (n:ℤ)<k) : Fits s n := by
  induction n with
  | zero => intro i j hi bi; omega
  | succ n ih =>
    rw [Nat.cast_succ] at lt ⊢
    have prior := ih (by omega)
    have w : Windows s ((n:ℤ)+1) := by
      intro a b c d aa ab bb cc cd dd lens odd
      exact win a b c d (by omega) ab (by omega) (by omega) cd (by omega) lens odd
    intro i j ip ib jp jb
    by_cases eq : i=j
    · subst i; linarith
    by_cases ie : i=(n:ℤ)+1
    · rw [ie]
      exact lastAgainst s n (by omega) mirror prior w j jp (by omega)
    by_cases je : j=(n:ℤ)+1
    · let t := fun a => -s a
      have mt : ∀ i, t (-i) = -t i := by intro v;unfold t;rw [mirror]
      have ft : Fits t n := by
        intro a b pa ba pb bb
        have h := prior b a pb bb pa ba
        unfold t
        linarith
      have h := lastAgainst t n (by omega) mt ft (negate_windows s lt win) i ip (by omega)
      unfold t at h
      rw [je]
      linarith
    exact prior i j ip (by omega) jp (by omega)

/-- The window inequalities are equivalent to rounded internal positions
and inward-bounded ends for an odd numerator and even denominator. -/
theorem windows_iff_rounding (s : ℤ → ℤ) (k : ℤ) (hk : 2≤k)
    (mirror : ∀ i, s (-i) = -s i) :
    Windows s k ↔ ∃ l q, 0<l ∧ q%2=1 ∧ IsCoprime q (2*l) ∧
      (∀ i, -k≤i → i<k → -l ≤ err s l q i) ∧
      (∀ i, -k<i → i≤k → err s l q i ≤ l) := by
  constructor
  · intro win
    have near := internalFits s k mirror win (k-1).toNat (by omega)
    have e : ((k-1).toNat:ℤ)=k-1 := by omega
    rw [e] at near
    obtain ⟨l,q,p,odd,cop,old,last⟩ := pickTop s (k-1) (by omega) mirror near
      (by rw [sub_add_cancel]; exact win)
    rw [sub_add_cancel] at old last
    refine ⟨l,q,p,odd,cop,?_,?_⟩
    · intro i il ir
      by_cases left : i= -k
      · have rev : err s l q (-k) = -err s l q k := by unfold err; rw [mirror]; ring
        rw [left,rev]
        omega
      exact (old i (by omega) ir).1
    · intro i il ir
      by_cases right : i=k
      · rw [right]; exact last
      exact (old i il (by omega)).2
  · rintro ⟨l,q,p,odd,_,a,b⟩
    exact rounded_windows s l q k p odd a b

#print axioms windows_iff_rounding

#print axioms extend
#print axioms negate_windows
#print axioms rounded_windows
end RoundedBoundaries
