import FromGolay

namespace GolayNearInterval

open Golay (Row binary complementary corr rowA)

def bit (s : Int) : Int := if s = 1 then 0 else 1

def alt (i : Nat) : Int := if i % 2 = 0 then 1 else -1

def sumAtOne (q : Nat) (f : Row) : Int :=
  ((List.range q).map f).sum

def sumAtNegOne (q : Nat) (f : Row) : Int :=
  sumAtOne q (fun i => alt i * f i)

private theorem sum_congr (q : Nat) (f g : Row)
    (h : ∀ i < q, f i = g i) : sumAtOne q f = sumAtOne q g := by
  unfold sumAtOne
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

private theorem sum_snoc (xs : List Int) (v : Int) : (xs ++ [v]).sum = xs.sum + v := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

private theorem reverse_sum (xs : List Int) : xs.reverse.sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sum_snoc, ih, Int.add_comm]

private theorem sum_reflect (q : Nat) (f : Row) :
    sumAtOne q (fun i => f (q - 1 - i)) = sumAtOne q f := by
  unfold sumAtOne
  have rev : (List.range q).reverse = (List.range q).map (fun i => q-1-i) := by
    simpa [← List.range_eq_range'] using (List.reverse_range' (s:=0) (n:=q))
  have eq := reverse_sum ((List.range q).map f)
  rwa [← List.map_reverse, rev, List.map_map] at eq

private theorem sum_neg (q : Nat) (f : Row) :
    sumAtOne q (fun i => -f i) = -sumAtOne q f := by
  unfold sumAtOne
  induction List.range q with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons, List.sum_cons, ih, Int.neg_add]

private theorem sum_const (q : Nat) (c : Int) :
    sumAtOne q (fun _ => c) = (q : Int) * c := by
  unfold sumAtOne
  change (List.map (Function.const Nat c) (List.range q)).sum = _
  rw [List.map_const, List.length_range]
  induction q with
  | zero => simp
  | succ q ih => simp [List.replicate_succ, ih, Int.add_mul, Int.add_comm]

private theorem anti_sum (q : Nat) (f : Row) (anti : ∀ i < q, f (q-1-i) = -f i) :
    sumAtOne q f = 0 := by
  have h := (sum_reflect q f).symm.trans (sum_congr q _ _ anti)
  rw [sum_neg] at h
  omega

private theorem sign_square (s : Int) (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with rfl | rfl <;> decide

private theorem alt_cases (i : Nat) : alt i = 1 ∨ alt i = -1 := by
  unfold alt
  split <;> simp

private theorem alt_reflect (q i : Nat) (hi : i < q) :
    alt i * alt (q-1-i) = alt (q-1) := by
  unfold alt
  repeat' split
  all_goals first | decide | omega

private theorem product_from_bit (a b c d : Int)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (h : (bit a + bit b) % 2 = (bit c + bit d) % 2) : a*b = c*d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all [bit]

/-- The coefficient congruence obtained from the residue-two norm identity. -/
theorem sign_from_mod_four (i : Nat) (b bRev d : Int)
    (hb : b = 1 ∨ b = -1) (hr : bRev = 1 ∨ bRev = -1)
    (hd : d = 1 ∨ d = -1)
    (congruent : (d - (2*(i : Int) + 1 + 2*(bit b + bit bRev))) % 4 = 0) :
    d = alt i * b * bRev := by
  rcases hb with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp only [bit, Int.reduceEq, if_true, if_false] at congruent <;>
    unfold alt <;> split <;> first | decide | omega

/-- Uniform odd-half-length argument for the near-interval residue equations.
The coefficient congruence and reflection parity are the mod-four consequences
of the residue identities. The scalar norm evaluations are supplied at ±1. -/
theorem odd_residue_classification (q : Nat) (a b c d : Row) (hq : 0 < q)
    (hb : binary q b) (hd : binary q d)
    (hmod : ∀ i < q,
      (d i - (2*(i : Int) + 1 + 2*(bit (b i) + bit (b (q-1-i))))) % 4 = 0)
    (href : ∀ i < q,
      (bit (d i) + bit (d (q-1-i))) % 2 = (bit (b i) + bit (b (q-1-i))) % 2)
    (minusNorm : (sumAtNegOne q a * sumAtNegOne q a) + (sumAtNegOne q b * sumAtNegOne q b) +
      (sumAtNegOne q c * sumAtNegOne q c) + (sumAtNegOne q d * sumAtNegOne q d) = 4*(q : Int))
    (plusNorm : (sumAtOne q a * sumAtOne q a) + (sumAtOne q b * sumAtOne q b) +
      (sumAtOne q c * sumAtOne q c) + (sumAtOne q d * sumAtOne q d) = 4*(q : Int))
    (cross : sumAtOne q a * sumAtOne q c + sumAtOne q d = 0)
    (same : (sumAtOne q a * sumAtOne q a) = (sumAtOne q c * sumAtOne q c)) : q = 1 ∨ q = 3 := by
  have reflection (i : Nat) (hi : i < q) : q-1-(q-1-i) = i := by omega
  have formula (i : Nat) (hi : i < q) :
      d i = alt i * b i * b (q-1-i) := by
    apply sign_from_mod_four i _ _ _ (hb i hi) (hb _ (by omega)) (hd i hi)
    exact hmod i hi
  have reflectionD (i : Nat) (hi : i < q) :
      d i * d (q-1-i) = alt (q-1) := by
    have hj : q-1-i < q := by omega
    rw [formula i hi, formula _ hj, reflection i hi]
    calc
      _ = (alt i * alt (q-1-i)) * ((b i * b i) * (b (q-1-i) * b (q-1-i))) := by ac_rfl
      _ = _ := by rw [alt_reflect q i hi, sign_square _ (hb i hi),
                         sign_square _ (hb _ hj)]; simp
  have reflectionB (i : Nat) (hi : i < q) :
      b i * b (q-1-i) = alt (q-1) := by
    have hj : q-1-i < q := by omega
    exact (product_from_bit _ _ _ _ (hd i hi) (hd _ hj) (hb i hi) (hb _ hj)
      (href i hi)).symm.trans (reflectionD i hi)
  have alternating (i : Nat) (hi : i < q) : d i = alt i * alt (q-1) := by
    rw [formula i hi, Int.mul_assoc, reflectionB i hi]
  have eval : sumAtNegOne q d = (q : Int) * alt (q-1) := by
    unfold sumAtNegOne
    rw [sum_congr q _ (fun _ => alt (q-1))]
    · exact sum_const q _
    · intro i hi
      rw [alternating i hi, ← Int.mul_assoc, sign_square _ (alt_cases i), Int.one_mul]
  have control : (q : Int) * (q : Int) ≤ 4*(q : Int) := by
    rw [eval] at minusNorm
    have nonneg (x : Int) : 0 ≤ x * x := by
      by_cases h : 0 ≤ x
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hn1 := nonneg (sumAtNegOne q a)
    have hn2 := nonneg (sumAtNegOne q b)
    have hn3 := nonneg (sumAtNegOne q c)
    rcases alt_cases (q-1) with ha | ha <;> rw [ha] at minusNorm <;>
      simp only [Int.mul_one, Int.mul_neg, Int.neg_mul, Int.neg_neg] at minusNorm <;> omega
  have maxQ : q ≤ 4 := by
    by_cases h : q ≤ 4
    · exact h
    · have hmul := Int.mul_le_mul_of_nonneg_right (show (5 : Int) ≤ (q : Int) by omega)
          (show (0 : Int) ≤ (q : Int) by omega)
      omega
  have oddQ : q % 2 = 1 := by
    by_cases h : q % 2 = 1
    · exact h
    · have hsign : alt (q-1) = -1 := by unfold alt; split <;> omega
      have antisym (f : Row) (hf : binary q f)
          (prod : ∀ i < q, f i * f (q-1-i) = alt (q-1)) :
          ∀ i < q, f (q-1-i) = -f i := by
        intro i hi
        have hp := prod i hi
        have hs := hf i hi
        rw [hsign] at hp
        rcases hs with hs | hs <;> rw [hs] at hp ⊢ <;> omega
      have hb0 := anti_sum q b (antisym b hb reflectionB)
      have hd0 := anti_sum q d (antisym d hd reflectionD)
      rw [hb0, hd0] at plusNorm
      rw [hd0] at cross
      have hac : sumAtOne q a = 0 ∨ sumAtOne q c = 0 :=
        Int.mul_eq_zero.mp (by omega)
      rcases hac with hzero | hzero <;> rw [hzero] at plusNorm same <;>
        simp only [Int.zero_mul] at plusNorm same <;> omega
  omega

/-- The reflected three-bit lag recurrence forces repetition with period four. -/
theorem period_four (m : Nat) (h : Nat → Nat)
    (bits : ∀ i ≤ m, h i < 2)
    (reflect : ∀ j, j + 2 ≤ m →
      h (m-j) = (1+h j+h (j+1)+h (j+2)) % 2)
    (i : Nat) (hi : i + 4 ≤ m) : h (i+4) = h i := by
  have r0 := reflect i (by omega)
  have r1 := reflect (i+1) (by omega)
  have r2 := reflect (i+2) (by omega)
  have r3 := reflect (m-i-2) (by omega)
  rw [show m-(m-i-2) = i+2 by omega,
      show m-i-2+1 = m-(i+1) by omega,
      show m-i-2+2 = m-i by omega,
      show m-i-2 = m-(i+2) by omega] at r3
  have h0 := bits i (by omega)
  have h4 := bits (i+4) hi
  rw [show i+1+1 = i+2 by omega, show i+1+2 = i+3 by omega] at r1
  rw [show i+2+1 = i+3 by omega, show i+2+2 = i+4 by omega] at r2
  omega

private theorem periodic_values (m : Nat) (h : Nat → Nat)
    (period : ∀ i, i+4 ≤ m → h (i+4) = h i) :
    ∀ i ≤ m, h i = h (i % 4) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases small : i < 4
    · rw [Nat.mod_eq_of_lt small]
    · have hrec := ih (i-4) (by omega) (by omega)
      have hp := period (i-4) (by omega)
      rw [show i-4+4 = i by omega] at hp
      rw [hp, hrec, show (i-4)%4 = i%4 by omega]

/-- Classification of the support bits after the near-interval lag recurrence
and its boundary equations have been obtained. Here m is p−2. -/
theorem classify_lag_bits (m : Nat) (hm : 2 ≤ m) (h : Nat → Nat)
    (bits : ∀ i ≤ m, h i < 2)
    (h0 : h 0 = 0) (h1 : h 1 = 0)
    (hend : h m = m % 2) (h2 : h 2 = (1 + h m) % 2)
    (reflect : ∀ j, j + 2 ≤ m → h (m-j) = (1+h j+h (j+1)+h (j+2)) % 2) :
    (m % 4 = 3 ∧ ∀ i ≤ m, h i = if i % 4 = 3 then 1 else 0) ∨
      (m % 4 = 0 ∧ ∀ i ≤ m, h i = if 2 ≤ i % 4 then 1 else 0) := by
  have period := period_four m h bits reflect
  have all := periodic_values m h period
  have hm4 := all m (by omega)
  have possible : m % 4 = 0 ∨ m % 4 = 3 := by
    by_cases hm1 : m % 4 = 1
    · rw [hm1, h1] at hm4
      omega
    · by_cases hm2 : m % 4 = 2
      · rw [hm2] at hm4
        omega
      · omega
  rcases possible with hcase | hcase
  · have mh : 4 ≤ m := by omega
    have r := reflect 2 (by omega)
    have v := all (m-2) (by omega)
    rw [show (m-2)%4=2 by omega] at v
    have hfour := period 0 (by omega)
    simp only [Nat.reduceAdd] at r hfour
    have hb := bits 3 (by omega)
    have htwo : h 2 = 1 := by omega
    have hthree : h 3 = 1 := by omega
    right
    refine ⟨hcase, ?_⟩
    intro i hi
    rw [all i hi]
    have range := Nat.mod_lt i (by decide : 0 < 4)
    have choice : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases choice with ho | ho | ho | ho <;> simp [ho, h0, h1, htwo, hthree]
  · have htwo : h 2 = 0 := by omega
    rw [hcase] at hm4
    have hthree : h 3 = 1 := by omega
    left
    refine ⟨hcase, ?_⟩
    intro i hi
    rw [all i hi]
    have range := Nat.mod_lt i (by decide : 0 < 4)
    have choice : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases choice with ho | ho | ho | ho <;> simp [ho, h0, h1, htwo, hthree]

private theorem sum_succ (f : Row) (m : Nat) :
    sumAtOne (m+1) f = sumAtOne m f + f m := by
  simp [sumAtOne, List.range_succ, sum_snoc]

private theorem sum_shift (f : Row) (m : Nat) :
    sumAtOne (m+1) f = f 0 + sumAtOne m (fun j => f (j+1)) := by
  induction m with
  | zero => simp [sumAtOne, List.range_succ]
  | succ m ih =>
    rw [sum_succ, ih, sum_succ]
    omega

private theorem sum_add (m : Nat) (f g : Row) :
    sumAtOne m (fun i => f i + g i) = sumAtOne m f + sumAtOne m g := by
  induction m with
  | zero => simp [sumAtOne]
  | succ m ih => rw [sum_succ, ih, sum_succ, sum_succ]; omega

private def castBit (h : Nat → Nat) : Row := fun i => h i

/-- The label parity sum on the edges of the near-interval support.
The first term counts interval edges, and the second the edge to the singleton. -/
def lagParitySum (m : Nat) (h : Nat → Nat) (k : Nat) : Int :=
  sumAtOne (m+1-k) (fun i => 1 + castBit h i + castBit h (i+k)) +
    if 2 ≤ k then 1 + castBit h (m+2-k) + castBit h (m+2) else 0

private theorem lagParitySum_expand (m : Nat) (h : Nat → Nat) (k : Nat) :
    lagParitySum m h k =
      (m+1-k : Nat) + sumAtOne (m+1-k) (castBit h) +
        sumAtOne (m+1-k) (fun i => castBit h (i+k)) +
      if 2 ≤ k then 1 + castBit h (m+2-k) + castBit h (m+2) else 0 := by
  unfold lagParitySum
  rw [sum_add, sum_add, sum_const, Int.mul_one]

/-- The parity equations at all positive lags imply the reflected
three-term relation and the boundary data, hence the two possible bit patterns. -/
theorem classify_parity_equations (m : Nat) (hm : 2 ≤ m) (h : Nat → Nat)
    (bits : ∀ i ≤ m+2, h i < 2) (first : h 0 = 0)
    (lags : ∀ k, 0 < k → k ≤ m+2 → lagParitySum m h k % 2 = 0) :
    (m % 4 = 3 ∧ ∀ i ≤ m, h i = if i % 4 = 3 then 1 else 0) ∨
      (m % 4 = 0 ∧ ∀ i ≤ m, h i = if 2 ≤ i % 4 then 1 else 0) := by
  have rightmost := bits (m+2) (by omega)
  have hp : h (m+2) = 1 := by
    have hp := lags (m+2) (by omega) (by omega)
    simp [lagParitySum, sumAtOne, castBit, first,
      show m+1-(m+2)=0 by omega,
      show 2 ≤ m+2 by omega] at hp
    omega
  have h1 : h 1 = 0 := by
    have h := lags (m+1) (by omega) (by omega)
    have hbit := bits 1 (by omega)
    simp [lagParitySum, sumAtOne, castBit, hp, show 2 ≤ m+1 by omega,
      show m+2-(m+1)=1 by omega] at h
    omega
  have hend : h m = m % 2 := by
    have lag := lags 1 (by omega) (by omega)
    have balance := (sum_succ (castBit h) m).symm.trans (sum_shift (castBit h) m)
    rw [lagParitySum_expand] at lag
    simp only [show m+1-1=m by omega, show ¬ 2 ≤ 1 by decide, if_false, Int.add_zero] at lag
    have hbit := bits m (by omega)
    simp only [castBit, first, Int.ofNat_zero, Int.zero_add] at balance
    simp only [castBit] at lag
    omega
  have h2 : h 2 = (1+h m)%2 := by
    have h := lags m (by omega) (by omega)
    have hbit := bits 2 (by omega)
    simp [lagParitySum, castBit, sumAtOne, first, hp, hm,
      show m+1-m=1 by omega, show m+2-m=2 by omega,
      List.range_succ] at h
    omega
  apply classify_lag_bits m hm h (fun i hi => bits i (by omega)) first h1 hend h2
  intro j hj
  let k := m-j
  have hk : 2 ≤ k := by omega
  have ej : m-k=j := by omega
  have hcur := lags k (by omega) (by omega)
  have hnext := lags (k+1) (by omega) (by omega)
  rw [lagParitySum_expand] at hcur hnext
  simp only [if_pos hk, if_pos (show 2 ≤ k+1 by omega),
    show m+1-k = j+1 by omega, show m+1-(k+1)=j by omega,
    show m+2-k=j+2 by omega, show m+2-(k+1)=j+1 by omega] at hcur hnext
  rw [sum_succ (castBit h), sum_shift (fun i => castBit h (i+k))] at hcur
  have eq :
      (fun i => castBit h (i+1+k)) = (fun i => castBit h (i+(k+1))) := by
    funext i
    rw [show i+1+k = i+(k+1) by omega]
  rw [eq] at hcur
  have hkbit := bits k (by omega)
  simp only [castBit, Nat.zero_add, Int.natCast_succ] at hcur hnext
  change h k = _
  omega

private theorem sum_split (f : Row) (a b : Nat) :
    sumAtOne (a+b) f = sumAtOne a f + sumAtOne b (fun i => f (i+a)) := by
  induction b with
  | zero => simp [sumAtOne]
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega, sum_succ, ih, sum_succ, Nat.add_comm a b]
    omega

private theorem sum_zero (m : Nat) (f : Row) (hz : ∀ i < m, f i = 0) :
    sumAtOne m f = 0 := by
  rw [sum_congr m f (fun _ => 0) hz, sum_const, Int.mul_zero]

private theorem sum_single (m j : Nat) (f : Row) (hj : j < m)
    (hz : ∀ i < m, i ≠ j → f i = 0) : sumAtOne m f = f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sum_succ]
    by_cases he : j = m
    · subst j
      rw [sum_zero m f (fun i hi => hz i (by omega) (by omega)), Int.zero_add]
    · rw [ih (by omega) (fun i hi hne => hz i (by omega) hne),
          hz m (by omega) (by omega), Int.add_zero]

private theorem sum_mod_four (m : Nat) (f g : Row)
    (h : ∀ i < m, (f i - g i) % 4 = 0) :
    (sumAtOne m f - sumAtOne m g) % 4 = 0 := by
  induction m with
  | zero => simp [sumAtOne]
  | succ m ih =>
    rw [sum_succ, sum_succ]
    have he := ih (fun i hi => h i (by omega))
    have hl := h m (by omega)
    omega

private theorem sum_scale (m : Nat) (f : Row) (a : Int) :
    sumAtOne m (fun i => a*f i) = a * sumAtOne m f := by
  induction m with
  | zero => simp [sumAtOne]
  | succ m ih => rw [sum_succ, sum_succ, ih, Int.mul_add]

/-- The common interval-plus-singleton support for the two sparse rows. -/
def support (m i : Nat) : Prop := i ≤ m ∨ i = m+2

private instance (m i : Nat) : Decidable (support m i) :=
  inferInstanceAs (Decidable (i ≤ m ∨ i = m+2))

def signedOnSupport (m : Nat) (x : Row) : Prop :=
  ∀ i < 2*(m+2), (support m i → x i = 1 ∨ x i = -1) ∧
    (¬support m i → x i = 0)

def label (x y : Row) (i : Nat) : Nat := if x i = y i then 0 else 1

private theorem labeled_signs (a b c d : Int)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    (a*c+b*d-2*(1+(if a=b then 0 else 1)+(if c=d then 0 else 1))) % 4 = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

private theorem support_edge (m k i : Nat) (hk : 0 < k) (hmax : k ≤ m+2) :
    (support m i ∧ support m (i+k)) ↔ i < m+1-k ∨ (2 ≤ k ∧ i = m+2-k) := by
  unfold support
  omega

private theorem sum_lag_shape (m k : Nat) (hk : 0 < k) (hmax : k ≤ m+2) (f : Row)
    (hz : ∀ i < 2*(m+2)-k, ¬(support m i ∧ support m (i+k)) → f i = 0) :
    sumAtOne (2*(m+2)-k) f =
      sumAtOne (m+1-k) f + if 2 ≤ k then f (m+2-k) else 0 := by
  let L := m+1-k
  let T := 2*(m+2)-k-L
  have splitEq : L+T = 2*(m+2)-k := by dsimp [L,T]; omega
  rw [← splitEq, sum_split]
  change _ = sumAtOne L f + _
  by_cases hk2 : 2 ≤ k
  · rw [if_pos hk2]
    let j := m+2-k-L
    have jpos : j < T := by dsimp [j,T,L]; omega
    have atj : j+L = m+2-k := by dsimp [j,L]; omega
    rw [sum_single T j (fun i => f (i+L)) jpos, atj]
    intro i hi he
    apply hz (i+L) (by omega)
    rw [support_edge m k _ hk hmax]
    dsimp [j] at he
    omega
  · rw [if_neg hk2, sum_zero T _]
    intro i hi
    apply hz (i+L) (by omega)
    rw [support_edge m k _ hk hmax]
    omega

/-- The parity equations used for the period-four argument follow from
ordinary positive-lag complementarity of the two signed sparse rows. -/
theorem parity_of_sparse_pair (m : Nat) (x y : Row)
    (hx : signedOnSupport m x) (hy : signedOnSupport m y)
    (hc : complementary (2*(m+2)) x y) :
    ∀ k, 0 < k → k ≤ m+2 → lagParitySum m (label x y) k % 2 = 0 := by
  intro k hk hmax
  let f : Row := fun i => x i * x (i+k) + y i * y (i+k)
  let g : Row := fun i =>
    if support m i ∧ support m (i+k) then
      1 + castBit (label x y) i + castBit (label x y) (i+k)
    else 0
  have comparable : ∀ i < 2*(m+2)-k, (f i - 2*g i) % 4 = 0 := by
    intro i hi
    have hi' : i < 2*(m+2) := by omega
    have hj : i+k < 2*(m+2) := by omega
    by_cases h : support m i ∧ support m (i+k)
    · have coe (j : Nat) :
          castBit (label x y) j = if x j = y j then 0 else 1 := by
        unfold castBit label
        split <;> rfl
      simp only [f, g, if_pos h, coe]
      exact labeled_signs _ _ _ _ ((hx i hi').1 h.1) ((hy i hi').1 h.1)
        ((hx _ hj).1 h.2) ((hy _ hj).1 h.2)
    · simp only [f, g, if_neg h, Int.mul_zero, Int.sub_zero]
      by_cases hl : support m i
      · have hr : ¬support m (i+k) := fun hr => h ⟨hl, hr⟩
        simp [(hx _ hj).2 hr, (hy _ hj).2 hr]
      · simp [(hx _ hi').2 hl, (hy _ hi').2 hl]
  have exact_zero : sumAtOne (2*(m+2)-k) f = 0 := by
    rw [show f = (fun i => x i*x (i+k)+y i*y (i+k)) by rfl, sum_add]
    exact hc k hk (by omega)
  have hmod := sum_mod_four (2*(m+2)-k) f (fun i => 2*g i) comparable
  rw [exact_zero, sum_scale] at hmod
  have shape := sum_lag_shape m k hk hmax g (by intro i _ ni; simp [g, ni])
  have shapeEq :
      sumAtOne (m+1-k) g + (if 2 ≤ k then g (m+2-k) else 0) =
        lagParitySum m (label x y) k := by
    unfold lagParitySum
    have initial := sum_congr (m+1-k) g
      (fun i => 1 + castBit (label x y) i + castBit (label x y) (i+k))
      (by intro i hi
          exact if_pos ((support_edge m k i hk hmax).mpr (Or.inl hi)))
    rw [initial]
    by_cases hk2 : 2 ≤ k
    · rw [if_pos hk2, if_pos hk2]
      have edge := (support_edge m k (m+2-k) hk hmax).mpr (Or.inr ⟨hk2, rfl⟩)
      dsimp [g]
      rw [if_pos edge, show m+2-k+k = m+2 by omega]
    · rw [if_neg hk2, if_neg hk2]
  rw [shape, shapeEq] at hmod
  omega

private theorem halves_support (a b : Int) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    ((a=b → (a+b)/2=1 ∨ (a+b)/2= -1) ∧ (a≠b → (a+b)/2=0)) ∧
    ((a≠b → (a-b)/2=1 ∨ (a-b)/2= -1) ∧ (a=b → (a-b)/2=0)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem half_products (a b c d : Int)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1) :
    a*c+b*d=2*(((a+b)/2)*((c+d)/2)+((a-b)/2)*((c-d)/2)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

private theorem corr_neg (n k : Nat) (f : Row) :
    corr n k (fun i => -f i) = corr n k f := by
  change sumAtOne (n-k) _ = sumAtOne (n-k) _
  apply sum_congr
  intro i _
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-- Extract the two complementary signed rows on the specified agreement support. -/
theorem sparse_of_binary (m : Nat) (x y : Row)
    (hx : binary (2*(m+2)) x) (hy : binary (2*(m+2)) y)
    (comp : complementary (2*(m+2)) x y)
    (agreement : ∀ i < 2*(m+2), (x i = y i) ↔ support m i) :
    let n := 2*(m+2)
    let l := FromGolay.leftHalf x y
    let r := FromGolay.reflect n (FromGolay.rightHalf x y)
    signedOnSupport m l ∧ signedOnSupport m r ∧ complementary n l r := by
  let n := 2*(m+2)
  let l := FromGolay.leftHalf x y
  let r := FromGolay.reflect n (FromGolay.rightHalf x y)
  have hl : signedOnSupport m l := by
    intro i hi
    have rule := (halves_support (x i) (y i) (hx i hi) (hy i hi)).1
    exact ⟨fun h => rule.1 ((agreement i hi).mpr h),
      fun h => rule.2 (fun eq => h ((agreement i hi).mp eq))⟩
  have hr : signedOnSupport m r := by
    intro i hi
    have hi' : i<n := hi
    have hj : n-1-i<n := by dsimp [n] at *; omega
    have hin : i ≤ n-1 := by dsimp [n] at *; omega
    have mir := Golay.mirror_agreement n (by dsimp [n]; omega) x y hx hy comp i hi'
    have rule := (halves_support _ _ (hx _ hj) (hy _ hj)).2
    have edge : support m i ↔ x (n-1-i) ≠ y (n-1-i) := (agreement i hi).symm.trans mir
    change _ ∧ _
    simp only [r, FromGolay.reflect, GolaySelector.intReverse, if_pos hin]
    refine ⟨fun hs => rule.1 (edge.mp hs), fun h => ?_⟩
    by_cases eq : x (n-1-i) = y (n-1-i)
    · exact rule.2 eq
    · exact False.elim (h (edge.mpr eq))
  have sparse_comp : complementary n l r := by
    intro k hk hkn
    change corr n k l + corr n k (FromGolay.reflect n (FromGolay.rightHalf x y)) = 0
    rw [FromGolay.corr_reflect]
    have ident :
        corr n k x + corr n k y =
          2*(corr n k l + corr n k (FromGolay.rightHalf x y)) := by
      change sumAtOne (n-k) _ + sumAtOne (n-k) _ =
        2*(sumAtOne (n-k) _ + sumAtOne (n-k) _)
      rw [← sum_add, ← sum_add, ← sum_scale]
      apply sum_congr
      intro i hi
      exact half_products _ _ _ _ (hx i (by omega)) (hy i (by omega))
        (hx (i+k) (by omega)) (hy (i+k) (by omega))
    have g := comp k hk hkn
    change corr n k x + corr n k y = 0 at g
    omega
  exact ⟨hl, hr, sparse_comp⟩

/-- Derive the two period-four label patterns directly from a binary Golay
pair with the stated near-interval first agreement selector, for p=m+2≥4.
Negating the reflected half-row normalizes the first label to zero. -/
theorem label_pattern_of_binary (m : Nat) (hm : 2 ≤ m) (x y : Row)
    (hx : binary (2*(m+2)) x) (hy : binary (2*(m+2)) y)
    (comp : complementary (2*(m+2)) x y)
    (agreement : ∀ i < 2*(m+2), (x i = y i) ↔ support m i) :
    ∃ r : Row, (r = FromGolay.reflect (2*(m+2)) (FromGolay.rightHalf x y) ∨
                r = fun i => -FromGolay.reflect (2*(m+2)) (FromGolay.rightHalf x y) i) ∧
      ((m % 4 = 3 ∧ ∀ i ≤ m, label (FromGolay.leftHalf x y) r i = if i%4=3 then 1 else 0) ∨
       (m % 4 = 0 ∧ ∀ i ≤ m, label (FromGolay.leftHalf x y) r i = if 2≤i%4 then 1 else 0)) := by
  let n := 2*(m+2)
  let l := FromGolay.leftHalf x y
  let r := FromGolay.reflect n (FromGolay.rightHalf x y)
  obtain ⟨hl, hr, sparse_comp⟩ := sparse_of_binary m x y hx hy comp agreement
  change signedOnSupport m l at hl
  change signedOnSupport m r at hr
  change complementary n l r at sparse_comp
  have final (v : Row) (hs : signedOnSupport m v) (hc : complementary n l v) (h0 : l 0 = v 0) :=
    classify_parity_equations m hm (label l v) (by intro i _; unfold label; split <;> decide)
      (by simp [label, h0]) (parity_of_sparse_pair m l v hl hs hc)
  by_cases he : l 0 = r 0
  · exact ⟨r, Or.inl rfl, final r hr sparse_comp he⟩
  · let v : Row := fun i => -r i
    have hs : signedOnSupport m v := by
      intro i hi
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (hr i hi).1 h with h1 | h1 <;> simp [v, h1]
      · simp [v, (hr i hi).2 h]
    have hc : complementary n l v := by
      intro k hk hkn
      change corr n k l + corr n k (fun i => -r i) = 0
      rw [corr_neg]
      exact sparse_comp k hk hkn
    have h0 : l 0 = v 0 := by
      have a := (hl 0 (by omega)).1 (Or.inl (by omega))
      have b := (hr 0 (by omega)).1 (Or.inl (by omega))
      dsimp [v]
      rcases a with a | a <;> rcases b with b | b <;> omega
    exact ⟨v, Or.inr rfl, final v hs hc h0⟩

/-- At p=3 the three nonempty lags each contain a single edge and require
opposite labels on all three pairs of occupied positions. -/
theorem no_half_length_three (x y : Row) (hx : binary 6 x) (hy : binary 6 y)
    (agreement : ∀ i < 6, (x i = y i) ↔ support 1 i) : ¬complementary 6 x y := by
  intro comp
  obtain ⟨hl, hr, hc⟩ := sparse_of_binary 1 x y hx hy comp agreement
  have lags := parity_of_sparse_pair 1 _ _ hl hr hc
  have h1 := lags 1 (by decide) (by decide)
  have h2 := lags 2 (by decide) (by decide)
  have h3 := lags 3 (by decide) (by decide)
  simp [lagParitySum, sumAtOne, castBit, List.range_succ] at h1 h2 h3
  omega

/-- Exact support shape for the first agreement selector in length 2p. -/
def nearAgreement (p : Nat) (x y : Row) : Prop :=
  ∀ i < 2*p, x i = y i ↔ i < p-1 ∨ i = p

private theorem witness (p a b : Nat)
    (norm : ∀ k : Fin (2*p), 0 < k.val →
      corr (2*p) k.val (rowA a) + corr (2*p) k.val (rowA b) = 0)
    (agree : ∀ i : Fin (2*p), rowA a i.val = rowA b i.val ↔ i.val < p-1 ∨ i.val = p) :
    ∃ x y, binary (2*p) x ∧ binary (2*p) y ∧ complementary (2*p) x y ∧
      nearAgreement p x y := by
  refine ⟨rowA a, rowA b, ?_, ?_, ?_, ?_⟩
  · intro i _
    unfold rowA
    split <;> simp
  · intro i _
    unfold rowA
    split <;> simp
  · intro k hk hnk
    exact norm ⟨k, hnk⟩ hk
  · intro i hni
    exact agree ⟨i, hni⟩

theorem near4 : ∃ x y, binary 4 x ∧ binary 4 y ∧ complementary 4 x y ∧
    nearAgreement 2 x y :=
  witness 2 0x8 0x2 (by decide) (by decide)

theorem near10 : ∃ x y, binary 10 x ∧ binary 10 y ∧ complementary 10 x y ∧
    nearAgreement 5 x y :=
  witness 5 0x353 0x83 (by decide) (by decide)

theorem near26 : ∃ x y, binary 26 x ∧ binary 26 y ∧ complementary 26 x y ∧
    nearAgreement 13 x y :=
  witness 13 0x3d952e7 0x2682e7 (by decide) (by decide)

#print axioms odd_residue_classification
#print axioms classify_lag_bits
#print axioms classify_parity_equations
#print axioms parity_of_sparse_pair
#print axioms label_pattern_of_binary
#print axioms no_half_length_three
#print axioms near4
#print axioms near10
#print axioms near26

end GolayNearInterval
