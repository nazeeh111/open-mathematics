import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import SupportCompression
import ReciprocalSelector

/-! Half-period descent, directly from the ordinary lag predicate. -/
namespace HalfDescent
open Polynomial Golay GolaySelector FromGolay ReciprocalSelector
set_option maxHeartbeats 1800000
noncomputable section
local notation "F" => ZMod 2

private theorem two : ∀ v : F, v=0 ∨ v=1 := by decide +kernel

private theorem constant {p : F[X]} (h : p.natDegree=0) : p=0 ∨ p=1 := by
  have e := eq_C_of_natDegree_eq_zero h
  rcases two (p.coeff 0) with d|d
  · left
    simpa [d] using e
  · right
    simpa [d] using e

/-- Bézout by monic division. Every nonzero binary polynomial is monic. -/
private theorem bezout (a b : F[X]) (nonzero : a ≠ 0 ∨ b ≠ 0)
    (cop : ∀ p : F[X], 0 < p.natDegree → p ∣ a → p ∣ b → False) :
    ∃ l r, a*l+b*r=1 := by
  by_cases hb : b=0
  · subst b
    have ha := nonzero.resolve_right (not_not.mpr rfl)
    have d : a.natDegree=0 :=
      Nat.eq_zero_of_not_pos (fun h => cop a h dvd_rfl (dvd_zero _))
    exact ⟨1,0,by simp [(constant d).resolve_left ha]⟩
  by_cases e : b=1
  · exact ⟨0,1,by simp [e]⟩
  have m : b.Monic := (two b.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hb)
  have c (p : F[X]) (d : 0<p.natDegree) (l : p ∣ b) (r : p ∣ a %ₘ b) : False :=
    cop p d (by rw [← modByMonic_add_div a m]; exact dvd_add r (dvd_mul_of_dvd_left l _)) l
  obtain ⟨l,r,h⟩ := bezout b (a %ₘ b) (.inl hb) c
  refine ⟨r,l-(a /ₘ b)*r,?_⟩
  rw [← h]
  rw [modByMonic_eq_sub_mul_div a m]
  ring
termination_by b.natDegree
decreasing_by exact natDegree_modByMonic_lt a m e

def Low (n : ℕ) (b : Coefficients) := mask F n b

def Full (n : ℕ) := Low n (unitRow n)

private theorem coeff (n : ℕ) (a : Coefficients) (i : ℕ) :
    (Low n a).coeff i = if i<n ∧ a i then 1 else 0 := mask_coeff _ _ _

private theorem full_coeff (n i : ℕ) :
    (Full n).coeff i = if i<n then 1 else 0 := by
  simp [Full,coeff,unitRow]

private theorem split (n : ℕ) (a : Coefficients) :
    Low (n+n) a = Low n a + X^n * Low n (fun i => a (n+i)) := by
  unfold Low mask enc
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [indicator,pow_add]
  ring

private theorem full_eq (n : ℕ) : Full n = ∑ i ∈ Finset.range n, X^i := by
  unfold Full Low mask enc
  apply Finset.sum_congr rfl
  intro i h
  simp [indicator,unitRow,Finset.mem_range.mp h]

private theorem full_add (n : ℕ) : Full (n+n) = (1+X^n)*Full n := by
  rw [full_eq,full_eq, Finset.sum_range_add, add_mul, one_mul, Finset.mul_sum]
  simp [pow_add]

private theorem twice (R : F[X]) : R+R=0 := by
  have e : (1 : F[X])+1=0 := by
    have h := congrArg (C : F →+* F[X]) (show (1:F)+1=0 by decide)
    simpa using h
  calc
    _ = (1+1)*R := by rw [add_mul,one_mul]
    _ = 0 := by rw [e,zero_mul]

private theorem geometric (n : ℕ) : (1+X)*Full n = 1+X^n := by
  rw [full_eq]
  induction n with
  | zero => simp [twice]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add,ih,add_mul,one_mul,← add_assoc,
        add_assoc (1 : F[X]) (X^n) (X^n),twice,add_zero,pow_succ']

private theorem nonempty {n : ℕ} (hn : 0<n) : Full n ≠ 0 := by
  intro e
  have h := full_coeff n 0
  rw [e,coeff_zero,if_pos hn] at h
  exact zero_ne_one h

private theorem full_degree {n : ℕ} (hn : 0<n) : (Full n).natDegree = n-1 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [full_coeff,if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [full_coeff,if_pos (by omega)]
    exact one_ne_zero

private theorem big {n : ℕ} (hn : 0<n) : 0 < (1+(X:F[X])^n).natDegree := by
  have e : (1+(X:F[X])^n).coeff n ≠ 0 := by
    rw [coeff_add,coeff_one,coeff_X_pow]
    simp [hn.ne']
  exact hn.trans_le (le_natDegree_of_ne_zero e)

private theorem low_eq {n : ℕ} (hn : 0<n) {a : Coefficients}
    (h : Full n ∣ Low n a) : Low n a = 0 ∨ Low n a = Full n := by
  obtain ⟨g,hg⟩ := h
  by_cases z : g=0
  · left; simp [hg,z]
  have bound : (Low n a).natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff,if_neg (by omega)]
  rw [hg,natDegree_mul (nonempty hn) z,full_degree hn] at bound
  have unit := (constant (p:=g) (by omega)).resolve_left z
  exact .inr (by rw [hg,unit,mul_one])

def Repeats (n : ℕ) (a : Coefficients) := ∀ i, i<n → a (n+i)=a i
def Changes (n : ℕ) (a : Coefficients) := ∀ i, i<n → a (n+i) = !(a i)
def Inter (a b : Coefficients) : Coefficients := fun i => a i && b i

private theorem repeat_poly {n : ℕ} {a : Coefficients} (h : Repeats n a) :
    Low (n+n) a = (1+X^n)*Low n a := by
  have e : Low n (fun i => a (n+i)) = Low n a := by
    ext i
    by_cases hi : i<n
    · rw [coeff,coeff,h i hi]
    · simp [coeff,hi]
  rw [split,e,add_mul,one_mul]

private theorem complement_poly {n : ℕ} {a : Coefficients} (h : Changes n a) :
    Low (n+n) a = (1+X^n)*Low n a + X^n*Full n := by
  have e : Low n (fun i => a (n+i)) = Low n a + Full n := by
    ext i
    rw [coeff, coeff_add, coeff, full_coeff]
    by_cases hi : i<n
    · rw [h i hi]
      cases t : a i <;> simp [hi,show (1:F)+1=0 by decide]
    · simp [hi]
  rw [split,e]
  ring

private theorem intersection {n : ℕ} {a b : Coefficients}
    (ha : Repeats n a) (hb : Changes n b) :
    Low (n+n) (Inter a b) = (1+X^n)*Low n (Inter a b) + X^n*Low n a := by
  have e : Low n (fun i => Inter a b (n+i)) = Low n (Inter a b) + Low n a := by
    ext i
    rw [coeff, coeff_add, coeff, coeff]
    by_cases hi : i<n
    · simp only [Inter,ha i hi,hb i hi]
      rcases Bool.eq_false_or_eq_true (a i) with u|u <;> rcases Bool.eq_false_or_eq_true (b i) with v|v <;>
        simp [u,v,hi,show (1:F)+1=0 by decide]
    · simp [hi]
  rw [split,e]
  ring

/-- Polynomial conditions used for the two half patterns. -/
private structure Data (n : ℕ) (a b : Coefficients) : Prop where
  identity : Low (n+n) a * Low (n+n) b = Full (n+n) * Low (n+n) (Inter a b)
  exclude : ∀ f : F[X], 0 < f.natDegree → f ∣ Low (n+n) a → f ∣ Low (n+n) b →
    f ∣ Low (n+n) (Inter a b) → f ∣ Full (n+n) → False

variable {n : ℕ} {a b : Coefficients}

private theorem Data.swap (h : Data n a b) : Data n b a := by
  have e : Inter b a = Inter a b := by funext i; simp [Inter,Bool.and_comm]
  refine ⟨?_,?_⟩
  · rw [e,mul_comm (Low _ b),h.identity]
  · rw [e]
    exact fun f d l r => h.exclude f d r l

private theorem both_repeat (hn : 0<n) (h : Data n a b)
    (ha : Repeats n a) (hb : Repeats n b) : False := by
  have ab : Repeats n (Inter a b) := by
    intro i hi
    simp [Inter,ha i hi,hb i hi]
  apply h.exclude _ (big hn)
  · rw [repeat_poly ha]; exact dvd_mul_right _ _
  · rw [repeat_poly hb]; exact dvd_mul_right _ _
  · rw [repeat_poly ab]; exact dvd_mul_right _ _
  · rw [full_add]; exact dvd_mul_right _ _

private theorem both_change (hn : 0<n) (h : Data n a b)
    (ha : Changes n a) (hb : Changes n b) : False := by
  have prod := h.identity
  rw [complement_poly ha,complement_poly hb,full_add,←geometric n] at prod
  have eq : ((1+X)*Low n a + X^n)*((1+X)*Low n b + X^n) =
      (1+X)*Low (n+n) (Inter a b) := by
    apply mul_left_cancel₀ (mul_ne_zero (nonempty hn) (nonempty hn))
    calc
      _ = ((1+X)*Full n*Low n a + X^n*Full n)*
          ((1+X)*Full n*Low n b + X^n*Full n) := by ring
      _ = _ := by rw [prod]; ring
  have z := congrArg (Polynomial.eval (1:F)) eq
  simp [show (1:F)+1=0 by decide] at z

private theorem mixed (hn : 0<n) (h : Data n a b)
    (ha : Repeats n a) (hb : Changes n b) : Low n b=0 ∨ Low n b=Full n := by
  have cop (f : F[X]) (d : 0<f.natDegree) (fa : f ∣ Low n a) (fj : f ∣ Full n) : False := by
    have fk : f ∣ 1+X^n := by rw [← geometric n]; exact dvd_mul_of_dvd_right fj _
    apply h.exclude f d
    · rw [repeat_poly ha]; exact dvd_mul_of_dvd_right fa _
    · rw [complement_poly hb]
      exact dvd_add (dvd_mul_of_dvd_left fk _) (dvd_mul_of_dvd_right fj _)
    · rw [intersection ha hb]
      exact dvd_add (dvd_mul_of_dvd_left fk _) (dvd_mul_of_dvd_right fa _)
    · rw [full_add]
      exact dvd_mul_of_dvd_right fj _
  have prod := h.identity
  rw [repeat_poly ha,complement_poly hb,full_add,intersection ha hb] at prod
  have k : (1+(X:F[X])^n) ≠ 0 := ne_zero_of_natDegree_gt (big hn)
  have eq : Low n a * Low n b = Full n * Low n (Inter a b) := by
    apply mul_left_cancel₀ (mul_ne_zero k k)
    apply (add_left_inj ((1+X^n) * X^n * Full n * Low n a)).mp
    calc
      _ = (1+X^n) * Low n a * ((1+X^n) * Low n b + X^n * Full n) := by ring
      _ = _ := by rw [prod]; ring
  obtain ⟨l,r,e⟩ := bezout (Low n a) (Full n) (.inr (nonempty hn)) cop
  apply low_eq hn
  refine ⟨Low n (Inter a b)*l+Low n b*r,?_⟩
  calc
    _ = Low n b * (Low n a*l+Full n*r) := by rw [e,mul_one]
    _ = Low n a * Low n b*l+Full n*Low n b*r := by ring
    _ = _ := by rw [eq]; ring

private theorem dichotomy (hn : 0<n) (h : Data n a b)
    (ha : Repeats n a ∨ Changes n a) (hb : Repeats n b ∨ Changes n b) :
    (Changes n a ∧ (Low n a=0 ∨ Low n a=Full n)) ∨
    (Changes n b ∧ (Low n b=0 ∨ Low n b=Full n)) := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (both_repeat hn h ha hb).elim
  · exact .inr ⟨hb, mixed hn h ha hb⟩
  · exact .inl ⟨ha, mixed hn h.swap hb ha⟩
  · exact (both_change hn h ha hb).elim

private theorem constant_half (ha : Changes n a) (h : Low n a=0 ∨ Low n a=Full n) :
    ∃ c : Bool, ∀ i, i<n+n → a i = if i<n then c else !c := by
  have uniform : ∃ c : Bool, ∀ i, i<n → a i = c := by
    rcases h with z|z
    · refine ⟨false,?_⟩
      intro i hi
      have p := coeff n a i
      rw [z,coeff_zero] at p
      cases e : a i <;> simp [e,hi] at p ⊢
    · refine ⟨true,?_⟩
      intro i hi
      have p := coeff n a i
      rw [z,full_coeff] at p
      cases e : a i <;> simp [e,hi] at p ⊢
  obtain ⟨c,all⟩ := uniform
  refine ⟨c,?_⟩
  intro i hi
  by_cases lt : i<n
  · simp [lt,all i lt]
  · have p := ha (i-n) (by omega)
    rw [show n+(i-n)=i by omega,all (i-n) (by omega)] at p
    rw [if_neg lt,p]

private theorem descend_one (hn : 0<n) (x y : Row)
    (hx : binary (n+n) x) (hy : binary (n+n) y) (hc : complementary (n+n) x y)
    (c : Bool) (uniform : ∀ i, i<n+n →
      agree (n+n) x y i = if i<n then c else !c) :
    ∃ a b, binary n a ∧ binary n b ∧ complementary n a b := by
  let offset := if c then 0 else n
  let s := (2^n-1 : ℕ) <<< offset
  have inRange (i : ℕ) : s.testBit i = true ↔ offset ≤ i ∧ i<offset+n := by
    simp [s,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
    omega
  have bound : offset ≤ n := by unfold offset; split <;> omega
  have placement : SupportCompression.Placement (n+n) n s (fun i => offset+i) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      exact ⟨by omega,(inRange _).mpr (by omega)⟩
    · intro i _ yi
      have e := (inRange i).mp yi
      exact ⟨i-offset,by omega,by omega⟩
    · intro i j ij _; omega
    · intro i j k l _ _ _ _ eq
      omega
  apply SupportCompression.descend placement (by omega) x y hx hy hc
  intro i hi
  have b := uniform i hi
  simp only [agree,hi,true_and] at b
  rw [b]
  apply Bool.eq_iff_iff.mpr
  rw [inRange]
  cases c <;> by_cases h : i<n <;> simp [offset,h]
  omega

/-- For n = 2 modulo 4, if both length-2n agreement masks have equal
or complementary halves there is a binary aperiodic pair of length n. -/
theorem half_period {n : ℕ} (hn : n%4=2) (x y : Row)
    (hx : binary (n+n) x) (hy : binary (n+n) y) (hc : complementary (n+n) x y)
    (hs : Repeats n (agree (n+n) x y) ∨ Changes n (agree (n+n) x y))
    (ht : Repeats n (agree (n+n) x (FromGolay.reflect (n+n) y)) ∨
          Changes n (agree (n+n) x (FromGolay.reflect (n+n) y))) :
    ∃ a b, binary n a ∧ binary n b ∧ complementary n a b := by
  have he : (n+n)%8=4 := by omega
  have d : Data n (agree (n+n) x y) (agree (n+n) x (FromGolay.reflect (n+n) y)) :=
    ⟨product_masks two he x y hx hy hc, fun _ hd => no_four two he x y hx hy hc hd⟩
  rcases dichotomy (n:=n) (by omega) d hs ht with h|h
  · obtain ⟨c,hc'⟩ := constant_half h.1 h.2
    exact descend_one (by omega) x y hx hy hc c hc'
  · obtain ⟨c,hc'⟩ := constant_half h.1 h.2
    refine descend_one (by omega) x (FromGolay.reflect (n+n) y) hx ?_ ?_ c hc'
    · intro i hi
      simp only [FromGolay.reflect,intReverse,if_pos (show i≤n+n-1 by omega)]
      exact hy _ (by omega)
    · intro k hk hk'
      rw [corr_reflect]
      exact hc k hk hk'

#print axioms half_period

private theorem fold (hn : 0<n) (a : Coefficients) (dvd : Full n ∣ Low (n+n) a) :
    Repeats n a ∨ Changes n a := by
  let s := fun i => a (n+i)
  let z := fun i => a i ^^ s i
  have sum : Low n z = Low n a + Low n s := by
    ext i
    rw [coeff,coeff_add,coeff,coeff]
    rcases Bool.eq_false_or_eq_true (a i) with e|e <;>
      rcases Bool.eq_false_or_eq_true (s i) with g|g <;> by_cases hi : i<n <;>
        simp [hi,z,e,g,show (1:F)+1=0 by decide]
  have e : Low n z = Low (n+n) a + (1+X^n)*Low n s := by
    rw [sum,split]
    change Low n a + Low n s =
      Low n a + X^n*Low n s + (1+X^n)*Low n s
    calc
      _ = Low n a + Low n s + (X^n*Low n s + X^n*Low n s) := by rw [twice,add_zero]
      _ = _ := by ring
  have hz : Full n ∣ Low n z := by
    rw [e,←geometric]
    exact dvd_add dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  rcases low_eq hn hz with h|h
  · left
    intro i hi
    have q := coeff n z i
    rw [h,coeff_zero] at q
    change s i = a i
    rcases Bool.eq_false_or_eq_true (a i) with l|l <;>
      rcases Bool.eq_false_or_eq_true (s i) with r|r <;> simp [hi,z,l,r] at q ⊢
  · right
    intro i hi
    have q := coeff n z i
    rw [h,full_coeff] at q
    change s i = !(a i)
    rcases Bool.eq_false_or_eq_true (a i) with l|l <;>
      rcases Bool.eq_false_or_eq_true (s i) with r|r <;> simp [hi,z,l,r] at q ⊢

theorem divisible (hn : n%4=2) (x y : Row)
    (hx : binary (n+n) x) (hy : binary (n+n) y) (hc : complementary (n+n) x y)
    (hs : Full n ∣ Low (n+n) (agree (n+n) x y))
    (ht : Full n ∣ Low (n+n) (agree (n+n) x (FromGolay.reflect (n+n) y))) :
    ∃ a b, binary n a ∧ binary n b ∧ complementary n a b :=
  half_period hn x y hx hy hc (fold (n:=n) (by omega) _ hs) (fold (n:=n) (by omega) _ ht)

theorem weight_zero (even : n%2=0) (pos : 0<n) (x y : Row)
    (hx : binary (n+n) x) (hy : binary (n+n) y) (hc : complementary (n+n) x y) :
    eval 1 (Low (n+n) (agree (n+n) x y)) = 0 := by
  let b := agree (n+n) x y
  let w := fun i => (indicator b i : F)
  have whole : eval 1 (Low (n+n) b) = ∑ i ∈ Finset.range (n+n), w i := by
    simp [Low,mask,enc,eval_finset_sum,w]
  rw [whole,Finset.sum_range_add,←Finset.sum_range_reflect w n,←Finset.sum_add_distrib]
  have eq (i : ℕ) (hi : i ∈ Finset.range n) : w (n-1-i) + w (n+i)=1 := by
    have ii := Finset.mem_range.mp hi
    have a := mirror_agreement (n+n) (by omega) x y hx hy hc (n-1-i) (by omega)
    rw [show n+n-1-(n-1-i)=n+i by omega] at a
    by_cases zz : x (n-1-i)=y (n-1-i)
    · simp [w,indicator,b,agree,show n-1-i<n+n by omega,zz,a.mp zz]
    · have ne : x (n+i)=y (n+i) := by by_contra h; exact zz (a.mpr h)
      simp [w,indicator,b,agree,show n+i<n+n by omega,zz,ne]
  rw [Finset.sum_congr rfl eq]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  have mul : ∃ l, n=2*l := ⟨n/2,by omega⟩
  obtain ⟨l,el⟩ := mul
  rw [el,Nat.cast_mul,Nat.cast_ofNat,show (2:F)=0 by decide,zero_mul]

private theorem doubled (m : ℕ) : Full (m+m) = (1+X)*(Full m)^2 := by
  rw [full_add,←geometric m]
  ring

private theorem increase {m : ℕ} (odd : m%2=1) (p : F[X])
    (div : Full m^2 ∣ p) (e : eval 1 p=0) : Full (m+m) ∣ p := by
  have w : eval 1 (Full m)=1 := by
    rw [full_eq,eval_finset_sum]
    simp only [eval_pow,eval_X,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    have eq : m=2*(m/2)+1 := by omega
    calc
      _ = ((2*(m/2)+1:ℕ) : F) := congrArg Nat.cast eq
      _ = 1 := by rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
                        show (2:F)=0 by decide,zero_mul,zero_add]
  obtain ⟨g,rfl⟩ := div
  rw [eval_mul,eval_pow,w,one_pow,one_mul] at e
  have h : (1+(X:F[X])) ∣ g := by
    have eq : -C (1:F)=1 := by
      rw [map_one]
      exact neg_eq_of_add_eq_zero_right (by rw [twice])
    rw [add_comm,← show X-C (1:F) = X+1 by rw [sub_eq_add_neg,eq]]
    exact dvd_iff_isRoot.mpr e
  rw [doubled,mul_comm (1+X)]
  exact mul_dvd_mul_left _ h

/-- Both agreement masks divisible by J_m², in the natural widths.
This includes the (2,2) case at 164. -/
theorem common_square {m : ℕ} (odd : m%2=1) (x y : Row)
    (hx : binary (4*m) x) (hy : binary (4*m) y) (hc : complementary (4*m) x y)
    (hs : Full m^2 ∣ Low (4*m) (agree (4*m) x y))
    (ht : Full m^2 ∣ Low (4*m) (agree (4*m) x (FromGolay.reflect (4*m) y))) :
    ∃ a b, binary (2*m) a ∧ binary (2*m) b ∧ complementary (2*m) a b := by
  rw [show 4*m=m+m+(m+m) by omega] at hx hy hc hs ht
  rw [show 2*m=m+m by omega]
  apply divisible (by omega) x y hx hy hc
  · exact increase odd _ hs (weight_zero (by omega) (by omega) x y hx hy hc)
  · apply increase odd _ ht
    apply weight_zero (by omega) (by omega) _ _ hx
    · intro i hi
      simp only [FromGolay.reflect,intReverse,if_pos (show i≤m+m+(m+m)-1 by omega)]
      exact hy _ (by omega)
    · intro k hk hk'
      rw [corr_reflect]
      exact hc k hk hk'

#print axioms divisible
#print axioms common_square

end
end HalfDescent
