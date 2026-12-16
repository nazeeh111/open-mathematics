import CommonFactor
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! Exact factor orders in the selector product, from integer aperiodic
cancellation. We work over an arbitrary field with exactly two elements. -/
open Polynomial Golay FromGolay GolaySelector CommonFactor
namespace ReciprocalSelector
set_option maxHeartbeats 1600000

noncomputable section
open scoped Classical
variable {K : Type*} [Field K]

def enc (K : Type*) [Ring K] (n : ℕ) (a : Row) : K[X] :=
  ∑ i ∈ Finset.range n, C (a i : K) * X^i

private theorem coefficients {R : Type*} [Ring R] (n : ℕ) (a : Row)
    (cut : ∀ i, n ≤ i → a i = 0) (t : ℕ) :
    (enc R n a).coeff t = (a t : R) := by
  simp only [enc, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases ht : t < n
  · simp [ht]
  · simp [ht, cut t (by omega)]

private theorem convolution {R : Type*} [Ring R] (a b : Row) (i : ℕ) :
    (intMul a b i : R) =
      ∑ j ∈ Finset.range (i+1), (a j : R) * (b (i-j) : R) := by
  induction i generalizing a with
  | zero => simp [intMul]
  | succ i ih =>
    rw [intMul,Int.cast_add,Int.cast_mul,ih,Finset.sum_range_succ' _ (i+1)]
    simp only [Nat.add_sub_add_right,Nat.sub_zero]
    rw [add_comm]

private theorem product_coeff {R : Type*} [Ring R] (a b : Row)
    (A B : R[X]) (ha : ∀ i, A.coeff i = (a i : R))
    (hb : ∀ i, B.coeff i = (b i : R)) (i : ℕ) :
    (A*B).coeff i = (intMul a b i : R) := by
  rw [convolution, coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  simp [ha,hb]

private theorem finite_mul (a b : Row) (ha : finiteRow a) (hb : finiteRow b) :
    finiteRow (intMul a b) := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  let A := enc ℤ (s+1) a
  let B := enc ℤ (t+1) b
  refine ⟨(A*B).natDegree, fun i hi => ?_⟩
  have e := product_coeff a b A B (coefficients _ a (fun _ h => hs _ (by omega)))
    (coefficients _ b (fun _ h => ht _ (by omega))) i
  rw [coeff_eq_zero_of_natDegree_lt hi, Int.cast_id] at e
  exact e.symm

def rep (p : K[X]) : Row := fun i => if p.coeff i = 0 then 0 else 1

private theorem finite_rep (p : K[X]) : finiteRow (rep p) :=
  ⟨p.natDegree, fun i hi => by simp [rep,coeff_eq_zero_of_natDegree_lt hi]⟩

theorem two_zero (two : ∀ v : K, v=0 ∨ v=1) : (2 : K) = 0 := by
  rcases two (1+1) with e|e
  · rw [one_add_one_eq_two] at e
    exact e
  · exact (one_ne_zero (add_left_cancel (e.trans (add_zero 1).symm))).elim

private theorem cast_zero (two : ∀ v : K, v=0 ∨ v=1) (z : ℤ) :
    (z : K) = 0 ↔ z % 2 = 0 := by
  have eq : (z : K) = ((z%2:ℤ) : K) := by
    calc
      _ = ((z%2+2*(z/2):ℤ) : K) := by rw [show z%2+2*(z/2)=z by omega]
      _ = _ := by rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,two_zero two]; simp
  rw [eq]
  rcases (show z%2=0 ∨ z%2=1 by omega) with h|h <;> simp [h]

private theorem divides (two : ∀ v : K, v=0 ∨ v=1)
    (a : Row) (ha : finiteRow a)
    (A f : K[X]) (he : ∀ i, A.coeff i = (a i : K)) (div : f ∣ A) :
    dividesModTwo (rep f) a := by
  obtain ⟨q,eq⟩ := div
  have rep_coeff (p : K[X]) (i : ℕ) : p.coeff i = (rep p i : K) := by
    rcases two (p.coeff i) with h|h <;> simp [rep,h]
  let b := intMul (rep f) (rep q)
  let r : Row := fun i => (a i - b i)/2
  have fr : finiteRow r := by
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := finite_mul _ _ (finite_rep f) (finite_rep q)
    exact ⟨s+t,fun i hi => by simp [r,b,hs i (by omega),ht i (by omega)]⟩
  refine ⟨rep q,r,finite_rep q,fr,?_⟩
  funext i
  change a i = b i + 2 * ((a i - b i)/2)
  have hm : (a i - b i)%2=0 := by
    apply (cast_zero two _).mp
    rw [Int.cast_sub, ← he,eq,product_coeff _ _ _ _ (rep_coeff f) (rep_coeff q)]
    exact sub_self _
  omega

private theorem supported (n : ℕ) (a : Row) (ha : ∀ i, n ≤ i → a i = 0) :
    (enc K n a).natDegree ≤ n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coefficients n a ha,ha _ (by omega),Int.cast_zero]

private theorem rev_coeff (n : ℕ) (a : Row) (ha : ∀ i, n ≤ i → a i = 0) (i : ℕ) :
    (Polynomial.reflect (n-1) (enc K n a)).coeff i = (intReverse (n-1) a i : K) := by
  rw [coeff_reflect,coefficients n a ha]
  by_cases hi : i ≤ n-1
  · simp [intReverse,hi,revAt_le hi]
  · simp [intReverse,hi,revAt,ha i (by omega)]

private theorem rev_dvd {w : ℕ} {f a : K[X]} (self : f.reverse = f)
    (ha : a.natDegree ≤ w) (div : f ∣ a) : f ∣ Polynomial.reflect w a := by
  by_cases hz : a = 0
  · simp [hz]
  obtain ⟨q,rfl⟩ := div
  rw [natDegree_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)] at ha
  have he : f.natDegree + (w-f.natDegree) = w := by omega
  have eq := reflect_mul f q (le_refl f.natDegree) (show q.natDegree ≤ w-f.natDegree by omega)
  rw [he] at eq
  rw [eq]
  exact ⟨_,congrArg (· * Polynomial.reflect (w-f.natDegree) q) self⟩

/-- A reciprocal prime factor of either part would divide both parts and
their reflections, contradicting the integral obstruction modulo four. -/
theorem no_reciprocal (two : ∀ v : K, v=0 ∨ v=1)
    {n : ℕ} (hn : n%8 = 4) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    {f : K[X]} (hf : Prime f) (self : f.reverse = f)
    (hd : 0 < f.natDegree) (h0 : f.coeff 0 ≠ 0) :
    ¬ f ∣ enc K n (Urow n x y) ∧ ¬ f ∣ enc K n (Vrow n x y) := by
  let u := Urow n x y
  let v := Vrow n x y
  let U := enc K n u
  let V := enc K n v
  let r := Polynomial.reflect (n-1) (R := K)
  have hu (i : ℕ) (h : n ≤ i) : u i = 0 := by simp [u,Urow,show ¬i<n by omega]
  have hv (i : ℕ) (h : n ≤ i) : v i = 0 := by simp [v,Vrow,show ¬i<n by omega]
  have norm : U * r U + V * r V = 0 := by
    ext i
    rw [coeff_add,product_coeff _ _ _ _ (coefficients n u hu) (rev_coeff n u hu),
        product_coeff _ _ _ _ (coefficients n v hv) (rev_coeff n v hv),
        coeff_zero,←Int.cast_add]
    apply (cast_zero two _).mpr
    have e := split_norm n (by omega) x y hx hy hc i
    dsimp only at e
    rw [e]
    split <;> omega
  have from_prod (A : K[X]) (d : A.natDegree ≤ n-1)
      (e : f ∣ A * r A) : f ∣ A := by
    rcases hf.dvd_or_dvd e with h|h
    · exact h
    · have dr : (r A).natDegree ≤ n-1 := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro i hi
        rw [show r = Polynomial.reflect (R := K) (n-1) from rfl, coeff_reflect]
        have hrev : revAt (n-1) i = i := by simp [revAt,not_le_of_gt hi]
        rw [hrev,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt d hi)]
      have z := rev_dvd self dr h
      have inv : Polynomial.reflect (n-1) (r A) = A := by
        ext i
        simp only [r,coeff_reflect,revAt_invol]
      rwa [inv] at z
  have bad (uu : f ∣ U) (vv : f ∣ V) : False := by
    have finite_rev (a : Row) : finiteRow (intReverse (n-1) a) :=
      ⟨n-1,fun i hi => by simp [intReverse,show ¬i≤n-1 by omega]⟩
    have top : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
    apply noCommon hn x y hx hy hc (rep f) f.natDegree hd
      (by simp [rep,h0]) (by simp only [rep,if_neg top])
      (fun i hi => by simp [rep,coeff_eq_zero_of_natDegree_lt hi])
    exact ⟨divides two u ⟨n,fun i h => hu i (by omega)⟩ U _ (coefficients n u hu) uu,
      divides two v ⟨n,fun i h => hv i (by omega)⟩ V _ (coefficients n v hv) vv,
      divides two _ (finite_rev u) (r U) _ (rev_coeff n u hu) (rev_dvd self (supported n u hu) uu),
      divides two _ (finite_rev v) (r V) _ (rev_coeff n v hv) (rev_dvd self (supported n v hv) vv)⟩
  constructor
  · intro uu
    apply bad uu
    apply from_prod V (supported n v hv)
    rw [eq_neg_of_add_eq_zero_right norm]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left uu _)
  · intro vv
    apply bad _ vv
    apply from_prod U (supported n u hu)
    rw [eq_neg_of_add_eq_zero_left norm]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left vv _)

#print axioms no_reciprocal

def indicator (b : Coefficients) : Row := fun i => if b i then 1 else 0

def mask (K : Type*) [Ring K] (n : ℕ) (b : Coefficients) : K[X] :=
  enc K n (indicator b)

private theorem parity_indicator (b : Coefficients) : parity ∘ indicator b = b := by
  funext i
  cases hv : b i <;> simp [indicator,parity,hv]

private theorem cast_mod (two : ∀ v : K, v=0 ∨ v=1) (z : ℤ) :
    (z : K) = if parity z then 1 else 0 := by
  by_cases h : z%2=0
  · simp [parity,h,(cast_zero two z).mpr h]
  · have hm : z%2=1 := by omega
    have hn : (z : K) ≠ 0 := fun hz => h ((cast_zero two z).mp hz)
    simp [parity,hm,(two (z : K)).resolve_left hn]

private theorem mask_product (two : ∀ v : K, v=0 ∨ v=1) (n : ℕ)
    (a b : Coefficients) (ha : ∀ i, n ≤ i → a i = false)
    (hb : ∀ i, n ≤ i → b i = false) (i : ℕ) :
    (mask K n a * mask K n b).coeff i = if GolaySelector.mul a b i then 1 else 0 := by
  have fa : ∀ j, n ≤ j → indicator a j = 0 := fun j hj => by simp [indicator,ha j hj]
  have fb : ∀ j, n ≤ j → indicator b j = 0 := fun j hj => by simp [indicator,hb j hj]
  unfold mask
  rw [product_coeff _ _ _ _ (coefficients n _ fa) (coefficients n _ fb),cast_mod two,
      parity_intMul,parity_indicator,parity_indicator]

private theorem cancel_powers {f b : K[X]} (hf : Prime f) (h : ¬ f ∣ b)
    (k : ℕ) (a : K[X]) : f^k ∣ a*b ↔ f^k ∣ a := by
  refine ⟨?_,fun z => dvd_mul_of_dvd_left z b⟩
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    intro e
    rw [pow_succ'] at e ⊢
    have d : f ∣ a*b := (dvd_mul_right f (f^k)).trans e
    obtain ⟨c,rfl⟩ := (hf.dvd_or_dvd d).resolve_right h
    rw [mul_assoc, mul_dvd_mul_iff_left hf.ne_zero] at e
    exact mul_dvd_mul_left _ (ih c e)

theorem product_masks (two : ∀ v : K, v=0 ∨ v=1)
    {n : ℕ} (hn : n%8=4) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) :
    let a := agree n x y
    let b := agree n x (FromGolay.reflect n y)
    mask K n a * mask K n b = mask K n (unitRow n) * mask K n (fun i => a i && b i) := by
  let a := agree n x y
  let b := agree n x (FromGolay.reflect n y)
  let j := unitRow n
  let w := fun i => a i && b i
  have ha (i : ℕ) (hi : n≤i) : a i=false := by simp [a,agree,not_lt.mpr hi]
  have hb (i : ℕ) (hi : n≤i) : b i=false := by simp [b,agree,not_lt.mpr hi]
  have hj (i : ℕ) (hi : n≤i) : j i=false := by simp [j,unitRow,not_lt.mpr hi]
  have hw (i : ℕ) (hi : n≤i) : w i=false := by simp [w,ha i hi]
  have e : mask K n a * mask K n b = mask K n j * mask K n w := by
    ext i
    rw [mask_product two n a b ha hb,mask_product two n j w hj hw]
    have p : (GolaySelector.mul a b i ^^ GolaySelector.mul j w i) = false := by
      have mm : parity ((n/2 : ℕ) : ℤ) = false := by simp [parity]; omega
      have z := from_golay n (by omega) x y hx hy hc i
      simpa only [mm,ite_self] using z
    have eq : GolaySelector.mul a b i = GolaySelector.mul j w i := by
      revert p
      cases GolaySelector.mul a b i <;> cases GolaySelector.mul j w i <;> decide
    rw [eq]
  exact e

/-- For every positive power of every reciprocal prime, the selector
product has exactly the same divisibility as the full interval. The
coefficient vectors on the left are the two actual agreement sets. -/
theorem exact_orders (two : ∀ v : K, v=0 ∨ v=1)
    {n : ℕ} (hn : n%8=4) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    {f : K[X]} (hf : Prime f) (self : f.reverse = f)
    (hd : 0 < f.natDegree) (h0 : f.coeff 0 ≠ 0) (k : ℕ) :
    f^k ∣ mask K n (agree n x y) * mask K n (agree n x (FromGolay.reflect n y)) ↔
      f^k ∣ mask K n (unitRow n) := by
  let a := agree n x y
  let b := agree n x (FromGolay.reflect n y)
  let j := unitRow n
  let w := fun i => a i && b i
  have ha (i : ℕ) (hi : n≤i) : a i=false := by simp [a,agree,not_lt.mpr hi]
  have hw (i : ℕ) (hi : n≤i) : w i=false := by simp [w,ha i hi]
  have e := product_masks two hn x y hx hy hc
  dsimp only at e
  have vw : enc K n (Vrow n x y) = mask K n w := by
    ext i
    have cut (u : Row) (l : ℕ) (h : n ≤ l) : Vrow n x u l = 0 := by
      simp [Vrow,not_lt.mpr h]
    rw [coefficients n _ (cut y),mask,coefficients n _ (fun l h => by simp [indicator,hw l h]),
        cast_mod two,cast_mod two]
    have pw : parity (indicator w i) = w i := congrFun (parity_indicator w) i
    rw [pw]
    have eq : parity (Vrow n x y i) = w i := by
      by_cases hi : i<n
      · have le : i≤n-1 := by omega
        have hj' : n-1-i<n := by omega
        have opposite := mirror_agreement n (by omega) x y hx hy hc i hi
        simp only [Vrow, rightHalf, leftHalf, FromGolay.reflect, intReverse,
                   w, a, b, agree, hi, le, if_true, true_and]
        rcases hx i hi with l|l <;> rcases hy i hi with r|r <;>
          rcases hx _ hj' with l'|l' <;> rcases hy _ hj' with r'|r' <;>
          simp only [l,r,l',r'] at opposite ⊢ <;> revert opposite <;> decide
      · simp [w,ha i (by omega),cut y i (by omega),parity]
    rw [eq]
  change f^k ∣ (mask K n a * mask K n b) ↔ f^k ∣ mask K n j
  change mask K n a * mask K n b = mask K n j * mask K n w at e
  rw [e,←vw]
  exact cancel_powers hf (no_reciprocal two hn x y hx hy hc hf self hd h0).2 k _

#print axioms exact_orders

theorem mask_coeff (n : ℕ) (b : Coefficients) (i : ℕ) :
    (mask K n b).coeff i = if i<n ∧ b i then 1 else 0 := by
  simp only [mask, enc, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hi : i<n <;> cases h : b i <;> simp [indicator,hi,h]

private theorem bit_id (n : ℕ) (hn : n%8=4) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (i : ℕ) (hi : i<n) :
    let a := agree n x y i
    let b := agree n x (FromGolay.reflect n y) i
    parity (Urow n x y i) = (a && !b) ∧
    parity (Vrow n x y i) = (a && b) ∧
    parity (intReverse (n-1) (Urow n x y) i) = (!a && b) ∧
    parity (intReverse (n-1) (Vrow n x y) i) = (!a && !b) := by
  have le : i≤n-1 := by omega
  have hj : n-1-i<n := by omega
  have lj : n-1-i≤n-1 := by omega
  have opposite := mirror_agreement n (by omega) x y hx hy hc i hi
  simp only [Urow, Vrow, rightHalf, leftHalf, FromGolay.reflect, intReverse,
             agree, hi, le, hj, lj, if_true, true_and,show n-1-(n-1-i)=i by omega]
  rcases hx i hi with l|l <;> rcases hy i hi with r|r <;>
    rcases hx _ hj with l'|l' <;> rcases hy _ hj with r'|r' <;>
      simp only [l,r,l',r'] at opposite ⊢ <;> revert opposite <;> decide

/-- No factor of positive degree divides both selectors, their intersection
and the full interval. This also treats non-reciprocal factors. -/
theorem no_four (two : ∀ v : K, v=0 ∨ v=1)
    {n : ℕ} (hn : n%8=4) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    {f : K[X]} (hd : 0 < f.natDegree) :
    let a := agree n x y
    let b := agree n x (FromGolay.reflect n y)
    f ∣ mask K n a → f ∣ mask K n b → f ∣ mask K n (fun i => a i && b i) →
      f ∣ mask K n (unitRow n) → False := by
  intro a b da db dw dj
  let A := mask K n a
  let B := mask K n b
  let W := mask K n (fun i => a i && b i)
  let J := mask K n (unitRow n)
  let u := Urow n x y
  let v := Vrow n x y
  let p := intReverse (n-1) u
  let q := intReverse (n-1) v
  have hu (i : ℕ) (h : n ≤ i) : u i = 0 := by simp [u,Urow,show ¬i<n by omega]
  have hv (i : ℕ) (h : n ≤ i) : v i = 0 := by simp [v,Vrow,show ¬i<n by omega]
  have hp (i : ℕ) (h : n ≤ i) : p i = 0 := by simp [p,intReverse,show ¬i≤n-1 by omega]
  have hq (i : ℕ) (h : n ≤ i) : q i = 0 := by simp [q,intReverse,show ¬i≤n-1 by omega]
  have data (i : ℕ) :
      (A-W).coeff i = (u i : K) ∧ W.coeff i = (v i : K) ∧
      (B-W).coeff i = (p i : K) ∧ (J-A-B+W).coeff i = (q i : K) := by
    simp only [A,B,J,W,coeff_add,coeff_sub,mask_coeff,unitRow]
    by_cases hi : i<n
    · have t := bit_id n hn x y hx hy hc i hi
      change parity (u i) = (a i && !b i) ∧ parity (v i) = (a i && b i) ∧
        parity (p i) = (!a i && b i) ∧ parity (q i) = (!a i && !b i) at t
      rw [cast_mod two,cast_mod two,cast_mod two,cast_mod two,t.1,t.2.1,t.2.2.1,t.2.2.2]
      cases h : a i <;> cases l : b i <;> simp [hi,h,l]
    · simp [hi,hu i (by omega),hv i (by omega),hp i (by omega),hq i (by omega)]
  have h0 : f.coeff 0 ≠ 0 := by
    obtain ⟨g,hg⟩ := dj
    have eq := congrArg (fun z : K[X] => z.coeff 0) hg
    intro z
    simp [mul_coeff_zero,z,mask_coeff,unitRow,show 0<n by omega] at eq
  have top : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)
  apply noCommon hn x y hx hy hc (rep f) f.natDegree hd
    (by simp only [rep,if_neg h0]) (by simp only [rep,if_neg top])
    (fun i hi => by simp [rep,coeff_eq_zero_of_natDegree_lt hi])
  exact ⟨divides two u ⟨n,fun i h => hu i (by omega)⟩ _ _ (fun i => (data i).1) (dvd_sub da dw),
    divides two v ⟨n,fun i h => hv i (by omega)⟩ _ _ (fun i => (data i).2.1) dw,
    divides two p ⟨n,fun i h => hp i (by omega)⟩ _ _ (fun i => (data i).2.2.1) (dvd_sub db dw),
    divides two q ⟨n,fun i h => hq i (by omega)⟩ _ _ (fun i => (data i).2.2.2)
      (dvd_add (dvd_sub (dvd_sub dj da) db) dw)⟩

#print axioms no_four
#print axioms product_masks

end
end ReciprocalSelector
