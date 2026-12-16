import MixedDesign
import PrimeTable
import Cyclic

/-! Mixed Williams columns on the nonzero residues. Label i represents i+1.
The shift code b determines the omitted rank. Codes above the midpoint
use the reflected profile, absorbing negation into the column multiplier. -/

namespace Balance.Mixed
open Finset Fold Interval Prime
variable {n : ℕ}

def offset (n b : ℕ) := min b (n-b)

/-- Twice the rank plus one, in a canonical orientation of each grid. -/
def mark (n b : ℕ) (x : Fin (n+1)) : ℤ :=
  let y := compressed (offset n b) x
  if 2*b ≤ n then y else 2*(n : ℤ) - y

/-- In a single column the nonzero argument of the grid is either
a fixed multiple of the row label, or of its inverse. -/
def Geometric (hp : (n+1).Prime) (f : Equiv.Perm (Fin n)) :=
  ∃ u : Fin n, (∀ i, f i = multiply hp u i) ∨ (∀ i, multiply hp i (f i) = u)

def Family (hp : (n+1).Prime) (P : Layout n) : Prop :=
  ∀ s, ∃ b : Fin (n+1), ∃ f : Equiv.Perm (Fin n), Geometric hp f ∧
    ∀ i, 2 * positions P i s + 1 = mark n b.val (f i).succ

lemma regular (hp : (n+1).Prime) {b : ℕ} (hb : 2*b ≤ n) :
    Family hp (design hp hb) := by
  intro s
  refine ⟨⟨b,by omega⟩, rowPerm hp s, ⟨s, .inl fun _ => rfl⟩, ?_⟩
  intro i
  change 2 * (((design hp hb).pos i s).val : ℤ) + 1 = mark n b (multiply hp s i).succ
  rw [position, mul_commuted hp i s]
  simp only [mark, offset, if_pos hb, min_eq_left (show b ≤ n-b by omega)]

lemma geom_either {hp : (n+1).Prime} {f : Equiv.Perm (Fin n)}
    (geom : Geometric hp f) (c : Fin n) (a : ℤ)
    (ha : a ≡ (↑(c.val+1 : ℕ) : ℤ) [ZMOD (↑(n+1:ℕ):ℤ)]) :
    EitherWay f (rowPerm hp c) a := by
  obtain ⟨u,hu|hu⟩ := geom
  · left
    intro i
    rw [stretch_for hp c _ a ha, hu, hu]
    change (multiply hp u (multiply hp c i)).succ = (multiply hp c (multiply hp u i)).succ
    rw [← mul_assoc_mod, ← mul_assoc_mod, mul_commuted hp u c]
  · right
    intro i
    rw [stretch_for hp c _ a ha]
    apply congrArg Fin.succ
    let t := (rowPerm hp c).symm i
    have ht : multiply hp c t = i := (rowPerm hp c).apply_symm_apply i
    apply (mul_bij hp t).injective
    change multiply hp t (f t) = _
    rw [hu, ← mul_assoc_mod, mul_commuted hp t c, ht, hu]

lemma mark_gap {P : Layout n} {s : Fin n} {f : Equiv.Perm (Fin n)}
    {b : ℕ} (form : ∀ i, 2 * positions P i s + 1 = mark n b (f i).succ)
    (i j : Fin n) :
    2 * |positions P i s - positions P j s| =
    |compressed (offset n b) (f i).succ - compressed (offset n b) (f j).succ| := by
  have aux (x y : ℤ) : 2 * |x-y| = |(2*x+1)-(2*y+1)| := by
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    norm_num
  rw [aux, form i, form j]
  simp only [mark]
  split_ifs
  · rfl
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]

lemma bound_offset {b : ℕ} (hb : b ≤ n) : 2 * offset n b ≤ n := by
  unfold offset
  omega

def MixedBound (b : Fin n → ℕ) : Prop :=
  ∀ c : Fin n, c.val ≠ 0 → ∀ a : ℤ,
    a ≡ (↑(c.val+1 : ℕ) : ℤ) [ZMOD (↑(n+1:ℕ):ℤ)] →
    2 * (n : ℤ) * low n ≤ ∑ s, reducedSum (n+1) (b s) a ∧
    ∑ s, reducedSum (n+1) (b s) a ≤ 2 * (n : ℤ) * (low n + 2)

lemma family_bounds {hp : (n+1).Prime} {P : Layout n} (form : Family hp P)
    (win : P.window) :
    ∃ b : Fin n → ℕ, (∀ s, 2 * b s ≤ n) ∧ MixedBound b := by
  choose codes fs geom marks using form
  refine ⟨fun s => offset n (codes s).val,
    fun s => bound_offset (by have := (codes s).isLt; omega), ?_⟩
  intro c hc a ha
  have each (s : Fin n) : reducedSum (n+1) (offset n (codes s).val) a =
      2 * ∑ i, |positions P i s - positions P (rowPerm hp c i) s| :=
    column_either _ (geom_either (geom s) c a ha) (mark_gap (marks s))
  have bounds (i : Fin n) :
      low n ≤ P.D i (rowPerm hp c i) ∧ P.D i (rowPerm hp c i) ≤ low n+2 := by
    have hw := win i (rowPerm hp c i)
      (fun e => hc ((mul_ident hp c i).mp e.symm))
    omega
  have small := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => (bounds i).1)
  have big := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => (bounds i).2)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at small big
  change 2 * (n : ℤ) * low n ≤ ∑ s, reducedSum (n+1) (offset n (codes s).val) a ∧
    ∑ s, reducedSum (n+1) (offset n (codes s).val) a ≤ 2 * (n : ℤ) * (low n + 2)
  simp_rw [each]
  rw [← mul_sum, sum_comm]
  change 2 * (n : ℤ) * low n ≤ 2 * ∑ i, P.D i (rowPerm hp c i) ∧
    2 * ∑ i, P.D i (rowPerm hp c i) ≤ 2 * (n : ℤ) * (low n + 2)
  constructor <;> linarith

lemma is_model {hp : (n+1).Prime} {P : Layout n} (h : Family hp P) (hn : 4 ≤ n) :
    ∃ u v, Model (positions P) u v := by
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨n-2,by omega⟩
  have neg : (-2:ℤ) ≡ (↑(d.val+1:ℕ) : ℤ) [ZMOD (↑(n+1:ℕ):ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨1, by unfold d; dsimp; omega⟩
  refine ⟨rowPerm hp c, rowPerm hp d, fun s => ?_⟩
  obtain ⟨b,f,geom,form⟩ := h s
  exact ⟨offset n b.val,f,bound_offset (by have := b.isLt; omega),
    geom_either geom c 3 (Int.ModEq.refl _),
    geom_either geom d (-2) neg,mark_gap form⟩

theorem large {hp : (n+1).Prime} {P : Layout n} (h : Family hp P)
    (hm : n % 6 = 4) (hn : 28 < n) : ¬ P.window := by
  intro win
  obtain ⟨u,v,model⟩ := is_model h (by omega)
  have H := different_shifts P hm _ model
  rw [(P.equality (by omega)).mpr win] at H
  have he : edit (positions P) (positions P) = 0 := by simp [edit]
  rw [he] at H
  have hq : (28:ℚ) < n := by exact_mod_cast hn
  have hpos : 0 < 2*(n:ℚ)*(n-28)/3 := by
    apply div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  linarith

end Balance.Mixed
