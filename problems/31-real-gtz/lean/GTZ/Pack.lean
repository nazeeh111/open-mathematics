import GTZ.Dual

/-! Signed integer coefficients packed into a single integer. -/
namespace GTZ.Pack

def radix : ℕ := 2^112

/-- We keep positive and negative contributions separate so that the kernel
can compute each packed sum using natural number arithmetic. The mass bounds
the absolute value of every coefficient, even after cancellation. -/
structure Code where
  pos : ℕ
  neg : ℕ
  mass : ℕ

def Code.val (a : Code) : ℤ := (a.pos : ℤ) - a.neg

def atom (i : ℕ) : Code := ⟨Nat.shiftLeft 1 (Nat.mul 112 i), 0, 1⟩

def zero : Code := ⟨0, 0, 0⟩

def Code.add (a b : Code) : Code :=
  ⟨Nat.add a.pos b.pos, Nat.add a.neg b.neg, Nat.add a.mass b.mass⟩

def Code.sub (a b : Code) : Code :=
  ⟨Nat.add a.pos b.neg, Nat.add a.neg b.pos, Nat.add a.mass b.mass⟩

def Code.mul (a : Code) : ℤ → Code
  | .ofNat n => ⟨Nat.mul a.pos n, Nat.mul a.neg n, Nat.mul a.mass n⟩
  | .negSucc n => ⟨Nat.mul a.neg n.succ, Nat.mul a.pos n.succ, Nat.mul a.mass n.succ⟩

private theorem val_atom (i : ℕ) : (atom i).val = (radix : ℤ)^i := by
  change ((1 <<< (112 * i) : ℕ) : ℤ) - (0 : ℕ) = _
  simp [Nat.shiftLeft_eq, pow_mul, radix]

private theorem val_add (a b : Code) : (a.add b).val = a.val + b.val := by
  simp [Code.val, Code.add]
  ring

private theorem val_sub (a b : Code) : (a.sub b).val = a.val - b.val := by
  simp [Code.val, Code.sub]
  ring

private theorem val_mul (a : Code) (k : ℤ) : (a.mul k).val = a.val * k := by
  cases k <;> simp [Code.mul, Code.val, Int.negSucc_eq] <;> ring

private theorem mass_mul (a : Code) (k : ℤ) : (a.mul k).mass = a.mass * k.natAbs := by
  cases k <;> rfl

/-- Both evaluations use the same coefficients. Allowing any sufficiently long
prefix lets us combine representations by taking the larger of their lengths. -/
def Rep (w : ℕ → ℝ) (c : Code) (x : ℝ) : Prop :=
  ∃ f : ℕ → ℤ, (∀ i, (f i).natAbs ≤ c.mass) ∧ ∃ N : ℕ, ∀ n ≥ N,
    (∑ i ∈ Finset.range n, f i * (radix : ℤ)^i) = c.val ∧
    (∑ i ∈ Finset.range n, (f i : ℝ) * w i) = x

theorem rep_atom (w : ℕ → ℝ) (i : ℕ) : Rep w (atom i) (w i) := by
  refine ⟨fun j => if j = i then 1 else 0, ?_, i+1, ?_⟩
  · intro j
    by_cases hj : j = i <;> simp [hj, atom]
  · intro n hn
    have hi : i < n := hn
    simp [val_atom, ite_mul, hi]

theorem rep_zero (w : ℕ → ℝ) : Rep w zero 0 := by
  refine ⟨fun _ => 0, ?_, 0, ?_⟩ <;> simp [zero, Code.val]

variable {w : ℕ → ℝ} {a b : Code} {x y : ℝ}

theorem Rep.replace (h : Rep w a x) (hv : b.val = a.val) (hm : b.mass = a.mass) :
    Rep w b x := by
  simpa only [Rep, hv, hm] using h

theorem Rep.add (ha : Rep w a x) (hb : Rep w b y) : Rep w (a.add b) (x + y) := by
  obtain ⟨f, hf, m, hfm⟩ := ha
  obtain ⟨g, hg, n, hgn⟩ := hb
  refine ⟨fun i => f i + g i, fun i =>
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf i) (hg i)), max m n, ?_⟩
  intro l hl
  obtain ⟨hfv, hfx⟩ := hfm l (le_trans (le_max_left _ _) hl)
  obtain ⟨hgv, hgy⟩ := hgn l (le_trans (le_max_right _ _) hl)
  simp only [val_add, Int.cast_add, add_mul, Finset.sum_add_distrib, hfv, hfx, hgv, hgy,
    and_self]

theorem Rep.sub (ha : Rep w a x) (hb : Rep w b y) : Rep w (a.sub b) (x - y) := by
  obtain ⟨f, hf, m, hfm⟩ := ha
  obtain ⟨g, hg, n, hgn⟩ := hb
  refine ⟨fun i => f i - g i, fun i =>
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hf i) (hg i)), max m n, ?_⟩
  intro l hl
  obtain ⟨hfv, hfx⟩ := hfm l (le_trans (le_max_left _ _) hl)
  obtain ⟨hgv, hgy⟩ := hgn l (le_trans (le_max_right _ _) hl)
  simp only [val_sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hfv, hfx, hgv, hgy,
    and_self]

theorem Rep.mul (ha : Rep w a x) (k : ℤ) : Rep w (a.mul k) (x * (k : ℝ)) := by
  obtain ⟨f, hf, m, hfm⟩ := ha
  refine ⟨fun i => f i * k, ?_, m, ?_⟩
  · intro i
    rw [Int.natAbs_mul, mass_mul]
    exact Nat.mul_le_mul_right _ (hf i)
  · intro n hn
    obtain ⟨hfv, hfx⟩ := hfm n hn
    simp only [val_mul, Int.cast_mul, ← hfv, ← hfx, Finset.sum_mul]
    constructor <;> exact Finset.sum_congr rfl (fun _ _ => mul_right_comm _ _ _)

private theorem coeff_zero (n : ℕ) (f : ℕ → ℤ)
    (hb : ∀ i, (f i).natAbs < radix)
    (hz : (∑ i ∈ Finset.range n, f i * (radix : ℤ)^i) = 0) :
    ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ'] at hz
    simp only [pow_zero, mul_one, pow_succ, ← mul_assoc, ← Finset.sum_mul] at hz
    have hd : (radix : ℤ) ∣ f 0 := by
      rw [eq_neg_of_add_eq_zero_right hz]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      rw [Int.natAbs_ofNat]
      exact hb 0)
    rw [h0, add_zero] at hz
    have hr : (radix : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by decide)
    rintro (_ | i) hi
    · exact h0
    · exact ih (fun j => f (j+1)) (fun j => hb (j+1))
        ((mul_eq_zero.mp hz).resolve_right hr) i (Nat.lt_of_succ_lt_succ hi)

theorem Rep.sound (h : Rep w a x) (hz : a.val = 0) (hm : a.mass < radix) : x = 0 := by
  obtain ⟨f, hf, n, hn⟩ := h
  obtain ⟨hv, hx⟩ := hn n le_rfl
  have hzero := coeff_zero n f (fun i => lt_of_le_of_lt (hf i) hm) (hv.trans hz)
  rw [← hx]
  exact Finset.sum_eq_zero fun i hi => by simp [hzero i (Finset.mem_range.mp hi)]

end GTZ.Pack
