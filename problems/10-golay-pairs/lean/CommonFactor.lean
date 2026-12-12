import FromGolay

/-! Modulo-four obstruction for the signed sparse reductions of a Golay pair.
A factor is given by its integral lift. All indexing is by ordinary powers. -/
namespace CommonFactor
open Golay GolaySelector FromGolay
local infixl:70 " ⋆ " => intMul
private def sh (a : Row) : Row := fun i => a (i+1)
private def plus (a b : Row) : Row := fun i => a i + b i
private def scale (c : Int) (a : Row) : Row := fun i => c * a i

private theorem step (a b : Row) (i : Nat) :
    (a ⋆ b) (i+1) = a 0 * b (i+1) + (sh a ⋆ b) i := rfl

private theorem step' (a b : Row) (i : Nat) :
    (a ⋆ b) (i+1) = a (i+1) * b 0 + (a ⋆ sh b) i := by
  induction i generalizing a with
  | zero => change a 0 * b 1 + a 1 * b 0 = a 1 * b 0 + a 0 * b 1
            omega
  | succ i ih =>
    rw [step, ih, step a (sh b)]
    simp only [sh]
    omega

private theorem comm (a b : Row) : a ⋆ b = b ⋆ a := by
  funext i
  induction i generalizing a b with
  | zero => exact Int.mul_comm _ _
  | succ i ih => rw [step, step' b a, ih (sh a) b, Int.mul_comm (a 0)]

private theorem dist (a b c : Row) : plus a b ⋆ c = plus (a ⋆ c) (b ⋆ c) := by
  funext i
  induction i generalizing a b with
  | zero => exact Int.add_mul _ _ _
  | succ i ih =>
    change (a 0 + b 0) * c (i+1) + (plus (sh a) (sh b) ⋆ c) i =
      (a ⋆ c) (i+1) + (b ⋆ c) (i+1)
    rw [ih, step, step, Int.add_mul]
    unfold plus
    omega

private theorem times (t : Int) (a b : Row) : scale t a ⋆ b = scale t (a ⋆ b) := by
  funext i
  induction i generalizing a with
  | zero => exact Int.mul_assoc _ _ _
  | succ i ih =>
    change t * a 0 * b (i+1) + (scale t (sh a) ⋆ b) i = t * (a ⋆ b) (i+1)
    rw [ih, step, Int.mul_add, Int.mul_assoc]
    rfl

private theorem assoc (a b c : Row) : (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c) := by
  funext i
  induction i generalizing a b with
  | zero => exact Int.mul_assoc _ _ _
  | succ i ih =>
    have h : sh (a ⋆ b) = plus (scale (a 0) (sh b)) (sh a ⋆ b) := rfl
    rw [step, h, dist, times, step a (b ⋆ c), step b c]
    change a 0 * b 0 * c (i+1) + (a 0 * (sh b ⋆ c) i + ((sh a ⋆ b) ⋆ c) i) = _
    rw [ih, Int.mul_assoc, Int.mul_add, Int.add_assoc]

def finiteRow (a : Row) : Prop := ∃ d, ∀ i, d < i → a i = 0

private theorem addFin {a b : Row} (ha : finiteRow a) (hb : finiteRow b) :
    finiteRow (plus a b) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  exact ⟨d+e, fun i hi => by simp [plus,hd i (by omega),he i (by omega)]⟩

private theorem mulFin {a b : Row} (ha : finiteRow a) (hb : finiteRow b) :
    finiteRow (a ⋆ b) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  refine ⟨d+e, ?_⟩
  intro i
  induction i generalizing a d with
  | zero => omega
  | succ i ih =>
    intro hi
    rw [step, he _ (by omega), Int.mul_zero, Int.zero_add]
    cases d with
    | succ d => exact ih (a := sh a) d (fun j hj => hd (j+1) (by omega)) (by omega)
    | zero =>
      have hz : sh a = scale 0 a := by funext j; simp [sh, scale, hd (j+1) (by omega)]
      rw [hz,times]
      simp [scale]

/-- An integral lift of divisibility modulo two, with finite quotient and error. -/
def dividesModTwo (f a : Row) : Prop :=
  ∃ q r, finiteRow q ∧ finiteRow r ∧ a = plus (f ⋆ q) (scale 2 r)

private theorem lift {f a b : Row} (ha : dividesModTwo f a) (hb : dividesModTwo f b)
    (fb : finiteRow b) :
    ∃ c, finiteRow c ∧ ∀ i, (a ⋆ b) i % 4 = (f ⋆ c) i % 4 := by
  obtain ⟨q,r,hq,hr,ea⟩ := ha
  obtain ⟨t,s,ht,_,eb⟩ := hb
  have fr : finiteRow (scale 2 r) := by
    obtain ⟨d,hd⟩ := hr
    exact ⟨d,fun i hi => by simp [scale,hd i hi]⟩
  refine ⟨plus (q ⋆ b) (t ⋆ scale 2 r),addFin (mulFin hq fb) (mulFin ht fr),?_⟩
  intro i
  rw [ea,dist,assoc,comm (scale 2 r) b,comm f (plus _ _),dist,
      comm (q ⋆ b) f,comm (t ⋆ scale 2 r) f]
  have e : b ⋆ scale 2 r = plus (f ⋆ (t ⋆ scale 2 r)) (scale 2 (scale 2 (r ⋆ s))) := by
    rw [eb,dist,assoc,times,comm s (scale 2 r),times]
  rw [e]
  simp only [plus,scale]
  omega

private theorem zeroMod (a b : Row) (i : Nat)
    (h : ∀ j, j ≤ i → b j % 4 = 0) : (a ⋆ b) i % 4 = 0 := by
  induction i generalizing a with
  | zero => simp [intMul, Int.mul_emod (a 0) (b 0) 4,h 0 (by omega)]
  | succ i ih =>
    rw [step,Int.add_emod,ih (sh a) (fun j hj => h j (by omega)),
        Int.mul_emod,h _ (by omega)]
    simp

private theorem top (a b : Row) (d j : Nat) (ha : a d = 1)
    (hb : ∀ i, j < i → b i % 4 = 0) (ht : ∀ i, d < i → a i = 0) :
    (a ⋆ b) (d+j) % 4 = b j % 4 := by
  induction d generalizing a with
  | zero =>
    have hz : sh a = scale 0 a := by funext i; simp [sh,scale,ht (i+1) (by omega)]
    cases j with
    | zero => simp [intMul,ha]
    | succ j => rw [Nat.zero_add,step,hz,times]; simp [scale,ha]
  | succ d ih =>
    rw [Nat.succ_add, step, Int.add_emod, Int.mul_emod,hb _ (by omega),
        ih (sh a) ha (fun i hi => ht (i+1) (by omega))]
    simp

private theorem noMono (f c : Row) (d k : Nat) (hd : 0 < d) (h0 : f 0 = 1)
    (ht : f d = 1) (hf : ∀ i, d < i → f i = 0) (hc : finiteRow c)
    (h : ∀ i, (f ⋆ c) i % 4 = if i = k then 2 else 0) : False := by
  have low (i : Nat) (hi : i < k) : c i % 4 = 0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have e := h i
      rw [if_neg (by omega)] at e
      cases i with
      | zero => simpa [intMul,h0] using e
      | succ i =>
        rw [step,h0,Int.one_mul,Int.add_emod,
            zeroMod _ c i (fun j hj => ih j (by omega) (by omega))] at e
        omega
  have high (j : Nat) (hj : k ≤ j) : c j % 4 = 0 := by
    obtain ⟨b,hb⟩ := hc
    suffices ∀ t i, b < i+t → k ≤ i → c i % 4 = 0 from this (b+1) j (by omega) hj
    intro t
    induction t with
    | zero => intro i hi _; simp [hb i (by omega)]
    | succ t ih =>
      intro i hi hk
      rw [← top f c d i ht (fun l hl => ih l (by omega) (by omega)) hf,h,if_neg (by omega)]
  have e := zeroMod f c k (fun j hj => if h' : j < k then low j h' else high j (by omega))
  rw [h,if_pos rfl] at e
  contradiction

/-- For n ≡ 4 mod 8 the signed sparse rows and their padded reversals
cannot all have a common positive-degree monic binary divisor with unit
constant term. No assumption on the order of two is needed. -/
theorem noCommon {n : Nat} (hn : n % 8 = 4) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (f : Row) (d : Nat) (hd : 0 < d) (h0 : f 0 = 1) (ht : f d = 1)
    (hf : ∀ i, d < i → f i = 0) :
    ¬ (dividesModTwo f (Urow n x y) ∧ dividesModTwo f (Vrow n x y) ∧
       dividesModTwo f (intReverse (n-1) (Urow n x y)) ∧
       dividesModTwo f (intReverse (n-1) (Vrow n x y))) := by
  rintro ⟨a,b,c,e⟩
  have fin (r : Row) : finiteRow (intReverse (n-1) r) :=
    ⟨n-1,fun i hi => by simp [intReverse,show ¬ i ≤ n-1 by omega]⟩
  obtain ⟨p,hp,ep⟩ := lift a c (fin _)
  obtain ⟨q,hq,eq⟩ := lift b e (fin _)
  apply noMono f (plus p q) d (n-1) hd h0 ht hf (addFin hp hq)
  intro i
  rw [comm f,dist,comm p f,comm q f]
  change ((f ⋆ p) i + (f ⋆ q) i) % 4 = _
  rw [Int.add_emod,←ep,←eq,←Int.add_emod,split_norm n (by omega) x y hx hy hc i]
  split <;> omega

#print axioms noCommon
end CommonFactor
