import Golay
import SelectorIdentity

namespace TernaryProduct

open GolaySelector

private abbrev Bits := Nat → Bool
private def sc (b : Bool) (f : Bits) : Bits := fun i => b && f i

private theorem binDist (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem fourXor (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem assocBits (a b c d e : Bool) :
    (((a && b) && c) ^^ ((a && d) ^^ e)) = ((a && ((b && c) ^^ d)) ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem removeTwice (a b c : Bool) :
    ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem madd (a b c : Bits) : mul (add a b) c = add (mul a c) (mul b c) := by
  funext n
  induction n generalizing a b with
  | zero => exact binDist ..
  | succ n ih =>
    change (((a 0 ^^ b 0) && c (n+1)) ^^ mul (add (tail a) (tail b)) c n) = _
    rw [ih]
    simp only [add,mul,binDist]; exact fourXor ..

private theorem msc (a : Bool) (b c : Bits) : mul (sc a b) c = sc a (mul b c) := by
  funext n
  induction n generalizing b with
  | zero => cases a <;> simp [mul, sc]
  | succ n ih =>
    change ((a && b 0 && c (n+1)) ^^ mul (sc a (tail b)) c n) = _
    rw [ih]
    cases a <;> simp [mul,sc]

private theorem tailMul (a b : Bits) :
    tail (mul a b) = add (sc (a 0) (tail b)) (mul (tail a) b) := by
  rfl

private theorem assoc (a b c : Bits) : mul (mul a b) c = mul a (mul b c) := by
  funext n
  induction n generalizing a b with
  | zero => simp [mul, Bool.and_assoc]
  | succ n ih =>
    change (((a 0 && b 0) && c (n+1)) ^^ mul (tail (mul a b)) c n) = _
    rw [tailMul,madd]
    simp only [add]
    rw [msc,ih]
    simp only [mul,sc]; exact assocBits ..

private theorem back (a b : Bits) (n : Nat) :
    mul a b (n+1) = ((a (n+1) && b 0) ^^ mul a (tail b) n) := by
  induction n generalizing a with
  | zero => simp [mul,tail,Bool.xor_comm]
  | succ n ih =>
    rw [mul,ih,mul]
    change (_ ^^ (_ ^^ _)) = (_ ^^ (_ ^^ _))
    rw [Bool.xor_left_comm]; rfl

private theorem comm (a b : Bits) : mul a b = mul b a := by
  funext n
  induction n generalizing a b with
  | zero => exact Bool.and_comm ..
  | succ n ih => rw [mul,back b a,ih,Bool.and_comm]

private theorem maddR (a b c : Bits) : mul a (add b c) = add (mul a b) (mul a c) := by
  rw [comm a (add b c),madd,comm b a,comm c a]

private theorem swapMiddle (a b c : Bits) : mul a (mul b c) = mul b (mul a c) := by
  rw [← assoc,comm a b,assoc]



/-- Eliminate the second outer row from two products with the same
support parity. Reversals can be arbitrary in this algebraic identity. -/
private theorem determinant (u v ur vr e f h : Bits)
    (x : add (mul u e) (mul vr f) = h)
    (y : add (mul v e) (mul ur f) = h) :
    mul (add ur vr) h = mul (add (mul u ur) (mul v vr)) e := by
  rw [madd]
  have hx := congrArg (mul ur) x.symm
  have hy := congrArg (mul vr) y.symm
  rw [hx,hy,maddR,maddR,madd,swapMiddle ur vr f,swapMiddle ur u e,
      swapMiddle vr v e,assoc u ur e,assoc v vr e]
  funext n
  simp only [add]; exact removeTwice ..

private theorem lowest (a b : Bits) (n : Nat) (hz : ∀ k, k<n → a k=false) :
    mul a b n = (a n && b 0) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [mul,hz 0 (by omega),Bool.false_and,Bool.false_xor]
    exact ih (tail a) (by intro k hk; exact hz (k+1) (by omega))

/-- If H has constant coefficient one, convolution by H detects the
least nonzero coefficient throughout a truncated power series. -/
private theorem truncated (a h : Bits) (d : Nat) (h0 : h 0=true)
    (hc : ∀ k, k<d → mul a h k=false) (n : Nat) (hn : n<d) : a n=false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have t := hc n hn
    rw [lowest a h n (by intro k hk; exact ih k hk (by omega)),h0,Bool.and_true] at t
    exact t

private def modRow (f : Golay.Row) : Bits := parity ∘ f

private theorem modReverse (f : Golay.Row) (d : Nat) :
    modRow (intReverse d f) = reverse d (modRow f) := by
  funext i
  by_cases hi : i≤d <;> simp [modRow,intReverse,reverse,hi,parity]

private theorem parityOp (a b : Int) :
    parity (a+b) = (parity a ^^ parity b) ∧ parity (a-b) = (parity a ^^ parity b) := by
  unfold parity
  have ha : a%2=0 ∨ a%2=1 := by omega
  have hb : b%2=0 ∨ b%2=1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Int.add_emod,Int.sub_emod,ha,hb]

private theorem convolveSum (f g : Golay.Row) (n : Nat) :
    intMul f g n = ((List.range (n+1)).map fun i => f i * g (n-i)).sum := by
  induction n generalizing f with
  | zero => simp [intMul,List.range_succ]
  | succ n ih =>
    rw [intMul,ih]
    rw [@List.range_succ_eq_map (n+1)]
    simp [Function.comp_def]

/-- Ordinary aperiodic autocorrelation at a positive distance, as a low
coefficient of multiplication by the padded reverse. -/
private theorem lowNorm (f : Golay.Row) (d k : Nat) (hk : k≤d) :
    intMul f (intReverse d f) k = Golay.corr (d+1) (d-k) f := by
  rw [convolveSum,Golay.corr,show d+1-(d-k)=k+1 by omega]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  simp [intReverse,show k-i≤d by omega,show d-(k-i)=i+(d-k) by omega]

private theorem normParity (u v : Golay.Row) (d : Nat)
    (hc : Golay.complementary (d+1) u v) (k : Nat) (hk : k<d) :
    add (mul (modRow u) (reverse d (modRow u)))
      (mul (modRow v) (reverse d (modRow v))) k = false := by
  have equation : intMul u (intReverse d u) k + intMul v (intReverse d v) k = 0 := by
    rw [lowNorm u d k (by omega),lowNorm v d k (by omega)]
    exact hc (d-k) (by omega) (by omega)
  have h := congrArg parity equation
  rw [(parityOp _ _).1,parity_intMul,parity_intMul] at h
  change (mul (modRow u) (modRow (intReverse d u)) k ^^
          mul (modRow v) (modRow (intReverse d v)) k) = false at h
  simpa [modReverse,add] using h

def firstOutput (d : Nat) (u v e f : Golay.Row) : Golay.Row :=
  fun k => intMul u e k - intMul (intReverse d v) f k

def secondOutput (d : Nat) (u v e f : Golay.Row) : Golay.Row :=
  fun k => intMul v e k + intMul (intReverse d u) f k

/-- Coefficients of the first signed product, reduced modulo two. -/
private theorem firstParity (d : Nat) (u v e f : Golay.Row) :
    modRow (firstOutput d u v e f) =
      add (mul (modRow u) (modRow e)) (mul (reverse d (modRow v)) (modRow f)) := by
  funext k
  change parity (_-_) = _
  rw [(parityOp _ _).2,parity_intMul,parity_intMul]
  rw [← modReverse]; rfl

private theorem secondParity (d : Nat) (u v e f : Golay.Row) :
    modRow (secondOutput d u v e f) =
      add (mul (modRow v) (modRow e)) (mul (reverse d (modRow u)) (modRow f)) := by
  funext k
  change parity (_+_) = _
  rw [(parityOp _ _).1,parity_intMul,parity_intMul]
  rw [← modReverse]; rfl

def ternary (z : Int) : Prop := z = -1 ∨ z = 0 ∨ z = 1

/-- In normalized product coordinates, common output support containing
zero forces the two complementary inner rows to have identical support. -/
theorem normalized_support (d : Nat) (u v e f : Golay.Row)
    (hu : ∀ i, ternary (u i)) (hv : ∀ i, ternary (v i))
    (headU : u 0 ≠ 0) (headV : v 0 ≠ 0)
    (hc : Golay.complementary (d+1) u v)
    (ox : ∀ i, ternary (firstOutput d u v e f i))
    (oy : ∀ i, ternary (secondOutput d u v e f i))
    (same : ∀ i, firstOutput d u v e f i ≠ 0 ↔ secondOutput d u v e f i ≠ 0)
    (start : firstOutput d u v e f 0 ≠ 0)
    (i : Nat) (hi : i≤d) : u i ≠ 0 ↔ v i ≠ 0 := by
  have eq : modRow (secondOutput d u v e f) = modRow (firstOutput d u v e f) := by
    funext k
    change parity _ = parity _
    rw [signed_support _ (oy k), signed_support _ (ox k)]
    simp only [same k]
  have h0 : modRow (firstOutput d u v e f) 0 = true := by
    change parity _ = true
    rw [signed_support _ (ox 0)]
    exact decide_eq_true start
  have det := determinant _ _ _ _ _ _ _ (firstParity d u v e f).symm
    ((secondParity d u v e f).symm.trans eq)
  have endBit : ∀ k, k<d → add (reverse d (modRow u)) (reverse d (modRow v)) k = false := by
    apply fun k hk => truncated _ _ d h0 ?_ k hk
    intro j hj
    rw [det,lowest _ _ j (by intro t ht; exact normParity u v d hc t (by omega)),
        normParity u v d hc j hj,Bool.false_and]
  by_cases h : i=0
  · subst i; exact ⟨fun _ => headV, fun _ => headU⟩
  have ha := endBit (d-i) (by omega)
  simp only [add,reverse,if_pos (show d-i≤d by omega),show d-(d-i)=i by omega] at ha
  change (parity (u i) ^^ parity (v i)) = false at ha
  rw [signed_support _ (hu i), signed_support _ (hv i)] at ha
  by_cases use : u i ≠ 0 <;> by_cases vs : v i ≠ 0 <;> simp_all


/-- Both product rows have independent binary signs throughout the same
positive interval and vanish afterwards; this implies common support. -/
theorem normalized_binary (d n : Nat) (hn : 0<n) (u v e f : Golay.Row)
    (hu : ∀ i, ternary (u i)) (hv : ∀ i, ternary (v i))
    (headU : u 0 ≠ 0) (headV : v 0 ≠ 0)
    (hc : Golay.complementary (d+1) u v)
    (ox : Golay.binary n (firstOutput d u v e f))
    (oy : Golay.binary n (secondOutput d u v e f))
    (zx : ∀ i, n≤i → firstOutput d u v e f i=0)
    (zy : ∀ i, n≤i → secondOutput d u v e f i=0)
    (i : Nat) (hi : i≤d) : u i ≠ 0 ↔ v i ≠ 0 := by
  apply normalized_support d u v e f hu hv headU headV hc
  · intro k
    by_cases hk : k<n
    · rcases ox k hk with h | h <;> simp [h,ternary]
    · simp [zx k (by omega),ternary]
  · intro k
    by_cases hk : k<n
    · rcases oy k hk with h | h <;> simp [h,ternary]
    · simp [zy k (by omega),ternary]
  · intro k
    by_cases hk : k<n
    · rcases ox k hk with h | h <;> rcases oy k hk with g | g <;> simp [h,g]
    · simp [zx k (by omega),zy k (by omega)]
  · rcases ox 0 hn with h | h <;> simp [h]
  · exact hi

def mark (a : Int) : Nat := if a=0 then 0 else 1

private def count (xs : List Int) : Nat := (xs.map mark).sum

private theorem count_zero (xs : List Int) (h : count xs = 0) : xs.sum=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change mark a + count xs = 0 at h
    have ha : a=0 := by
      by_cases hz : a=0
      · exact hz
      · simp [mark,hz] at h
    have hb : count xs=0 := by omega
    simp [ha,ih hb]

private theorem minimumTerms (xs : List Int) : mark xs.sum ≤ count xs := by
  by_cases h : count xs=0
  · simp [count_zero xs h,mark,h]
  · unfold mark
    split <;> omega

private def rawTotal (groups : List (List Int)) : Nat := (groups.map count).sum
private def outputTotal (groups : List (List Int)) : Nat :=
  (groups.map (fun xs => mark xs.sum)).sum

private theorem output_le_raw (groups : List (List Int)) : outputTotal groups ≤ rawTotal groups := by
  induction groups with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (minimumTerms a) ih

/-- If the occupied outputs attain the count of input contributions, every
occupied coefficient has exactly one nonzero term and empty ones have none. -/
theorem one_contribution (groups : List (List Int))
    (eq : (groups.map (fun xs => mark xs.sum)).sum = (groups.map (fun xs => (xs.map mark).sum)).sum)
    (xs : List Int) (mem : xs ∈ groups) : (xs.map mark).sum = mark xs.sum := by
  change outputTotal groups = rawTotal groups at eq
  change count xs = mark xs.sum
  induction groups with
  | nil => simp at mem
  | cons a t ih =>
    change mark a.sum + outputTotal t = count a + rawTotal t at eq
    have h1 := minimumTerms a
    have h2 := output_le_raw t
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · exact ih h (by omega)

private def terms (f g : Golay.Row) (k : Nat) : List Int :=
  (List.range (k+1)).map fun i => f i * g (k-i)

private theorem append_sum (a b : List Int) :
    (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x t ih => simp [ih,Int.add_assoc]

private theorem negative_sum (a : List Int) :
    (a.map (fun x => -x)).sum = -a.sum := by
  induction a with
  | nil => rfl
  | cons x t ih => simp [ih]; omega

/-- The literal raw product terms, including zero terms, at both outputs. -/
def rawOutputs (d : Nat) (u v e f : Golay.Row) (k : Nat) : List Int × List Int :=
  (terms u e k ++ (terms (intReverse d v) f k).map (fun x => -x),
   terms v e k ++ terms (intReverse d u) f k)

theorem raw_sums (d : Nat) (u v e f : Golay.Row) (k : Nat) :
    (rawOutputs d u v e f k).1.sum = firstOutput d u v e f k ∧
    (rawOutputs d u v e f k).2.sum = secondOutput d u v e f k := by
  simp only [rawOutputs,append_sum,negative_sum,terms,firstOutput,secondOutput,convolveSum,
    Int.sub_eq_add_neg, and_self]

#print axioms normalized_binary
#print axioms one_contribution
#print axioms raw_sums

end TernaryProduct
