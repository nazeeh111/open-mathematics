import Monotone.Uniform

/-! Raw discounted prediction fees and an ordinary, fully expanded
tree on the uniform cube. The two subtrees remain distinct even when
the stored continuation is identical. -/
namespace CubeTree.Discount
open Tree Finset
variable {I : Type}

def step (x y : ℕ) := min (max x (y+4)) (max (x+4) y) - 1

def fee : Tree I → ℕ
| .leaf _ => 0
| .ask _ l r => step (fee l) (fee r)

theorem predict (x y : ℕ) :
    step x y = if y > x then max (x+4) y - 1 else max x (y+4) - 1 := by
  unfold step
  split <;> omega

theorem plug_fee (u a b : Tree I) :
    fee (u.plug a b) ≤ fee u + max (fee a) (fee b) := by
  induction u with
  | leaf z => cases z <;> simp [plug,fee]
  | ask i l r hl hr =>
    rw [plug, fee, fee]
    unfold step
    omega

theorem rank_truncated (u : Tree I) (d : ℕ) :
    4 * (u.cap d).rank ≤ fee u + d := by
  induction d generalizing u with
  | zero => simp [cap,rank]
  | succ d ih =>
    cases u with
    | leaf => simp [cap,rank]
    | ask i a b =>
      have ha := ih a
      have hb := ih b
      rw [cap,rank,fee]
      unfold step fork
      split <;> omega

theorem paid_tail {d k e m : ℕ} (depth : d = 8*(k+e))
    (good : 4*m ≤ k+d) :
    2^e * (3^d * 2^m) ≤ 4^d := by
  have exp : e + m ≤ 3 * (k+e) := by omega
  calc
    _ = 2^(e+m) * 3^d := by rw [pow_add]; ring
    _ ≤ 2^(3*(k+e)) * 3^d :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) exp)
    _ = (2^3 * 3^8)^(k+e) := by rw [depth,pow_mul,pow_mul,mul_pow]
    _ ≤ (4^8)^(k+e) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [depth,pow_mul]

theorem omitted (t : Tree I) (i : I) (d : ℕ) (h : t.omitBit i) :
    (t.cap d).omitBit i := by
  induction d generalizing t with
  | zero => trivial
  | succ d ih =>
    cases t with
    | leaf => trivial
    | ask j l r => exact ⟨h.1, ih l h.2.1, ih r h.2.2⟩

theorem clean (t : Tree I) (d : ℕ) (h : t.fresh) : (t.cap d).fresh := by
  induction d generalizing t with
  | zero => trivial
  | succ d ih =>
    cases t with
    | leaf => trivial
    | ask i l r =>
      exact ⟨omitted l i d h.1,omitted r i d h.2.1,ih l h.2.2.1,ih r h.2.2.2⟩

theorem cap_twice (t : Tree I) (d : ℕ) : (t.cap d).cap d = t.cap d := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih => cases t <;> simp [cap,ih]

theorem reach (t : Tree I) (d : ℕ) (x : I → Bool) :
    (t.cap d).long x d = t.long x d := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih => cases t <;> simp [cap,long,ih]

/-- Whole-cube error. There is no restriction on the number or mass
of the individual leaves at depth d. -/
theorem guarantee [DecidableEq I] [Fintype I] (t : Tree I)
    (f : (I → Bool) → Bool) (d e k : ℕ) (depth : d = 8*(k+e))
    (budget : fee t ≤ k) (fresh : t.fresh)
    (exact_early : ∀ x, t.long x d = false → t.eval x = f x) :
    (t.cap d).leaves ≤ 2^d ∧ 2^e * ((t.cap d).bad f).card ≤ Fintype.card (I → Bool) := by
  have early (x) (h : (t.cap d).long x d = false) : (t.cap d).eval x = f x := by
    rw [reach] at h
    exact (t.agree_short x d h).trans (exact_early x h)
  have q := (Tree.compile (t.cap d) d (clean t d fresh) f early).2
  rw [cap_twice] at q
  have r := paid_tail depth ((rank_truncated t d).trans (Nat.add_le_add_right budget d))
  refine ⟨cap_size t d,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^d from Nat.pow_pos (by decide))
  calc
    _ = 2^e * (4^d * ((t.cap d).bad f).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (2^e) q
    _ = 2^e * (3^d * 2^(t.cap d).rank) * Fintype.card (I → Bool) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ r

end CubeTree.Discount
