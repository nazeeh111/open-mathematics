import Equality
import Mathlib.Data.ZMod.Basic

/-!
# A small kernel checker for cyclic position tables

Only the indexing of the list wraps around. The absolute difference is
taken on ordinary integers. The checker tests all nonzero shifts.
-/

namespace Balance
open Finset

def Attains (n : ℕ) : Prop :=
  ∃ (L : Fin n → Fin n → Fin n) (h : IsLatin L),
    (layoutOf h).imbalance = 4*(n : ℚ)*(n-1)/9

lemma Layout.attains {n : ℕ} (P : Layout n) (hn : n % 3 = 1) (h : P.window) :
    Attains n := by
  refine ⟨P.square, P.latin, ((layoutOf P.latin).equality hn).mpr ?_⟩
  simpa only [Layout.window, Layout.D, Layout.recover] using h

namespace Cyclic

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => (allBelow f k && f k)

theorem all_iff (f : ℕ → Bool) (n : ℕ) :
    allBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, h'⟩ i hi
      by_cases e : i = n
      · exact e.symm ▸ h'
      · exact h i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (total f k) (f k)

theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    (total f n : ℤ) = ∑ i : Fin n, (f i.val : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i : ℤ))]
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change (((total f n + f n : ℕ) : ℤ)) = _
    rw [Nat.cast_add, ih, sum_range_succ]

def gap (x y : ℕ) := Nat.add (Nat.sub x y) (Nat.sub y x)

theorem gap_eq (x y : ℕ) : (gap x y : ℤ) = |(x : ℤ)-y| := by
  change (((x-y + (y-x) : ℕ) : ℤ)) = _
  rw [abs_eq_max_neg]
  omega

def shift (n : ℕ) (f : ℕ → ℕ) (d : ℕ) :=
  total (fun x => gap (f x) (f (Nat.mod (Nat.add x d) n))) n

def bijection (n : ℕ) (f : ℕ → ℕ) := allBelow (fun i =>
  Nat.ble (Nat.add (f i) 1) n &&
  allBelow (fun j => !(Nat.beq (f i) (f j)) || Nat.beq i j) n) n

def test (n : ℕ) (f : ℕ → ℕ) : Bool :=
  bijection n f && allBelow (fun d =>
    let v := Nat.mul 3 (shift n f d)
    let w := Nat.mul n (Nat.add n 1)
    Nat.beq d 0 || Nat.beq (Nat.add v 2) w || Nat.beq v (Nat.add w 4)) n

theorem sound {n : ℕ} (hn : n % 3 = 1) (f : ℕ → ℕ) (h : test n f = true) :
    Attains n := by
  letI : NeZero n := ⟨by omega⟩
  rw [test, Bool.and_eq_true, bijection, all_iff, all_iff] at h
  have hf (i : Fin n) : f i.val < n := by
    have hi := (Bool.and_eq_true _ _).mp (h.1 i.val i.isLt) |>.1
    rw [Nat.ble_eq] at hi
    exact hi
  let e : Fin n → Fin n := fun i => ⟨f i.val, hf i⟩
  have he : Function.Injective e := by
    intro i j hij
    have hh := (Bool.and_eq_true _ _).mp (h.1 i.val i.isLt) |>.2
    rw [all_iff] at hh
    have heq : f i.val = f j.val := congrArg Fin.val hij
    have hb := hh j.val j.isLt
    rw [heq] at hb
    apply Fin.ext
    simpa [Nat.beq_eq] using hb
  let E := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he)
  let P : Layout n :=
    { pos := fun i => (Equiv.addRight i).trans E
      col := fun s => ((Equiv.addLeft s).trans E).bijective }
  apply P.attains hn
  intro i j hij
  let d := j-i
  have hd : d.val ≠ 0 := by
    intro hd
    have hz : d = 0 := Fin.ext hd
    exact hij (sub_eq_zero.mp hz).symm
  have eq : (shift n f d.val : ℤ) = P.D i j := by
    unfold shift Layout.D
    rw [total_eq, ← Equiv.sum_comp (Equiv.addRight i)
      (fun x => (gap (f x.val) (f (Nat.mod (Nat.add x.val d.val) n)) : ℤ))]
    refine sum_congr rfl fun s _ => ?_
    change (gap (f (s+i).val) (f ((s+i+d).val)) : ℤ) =
      |(f (s+i).val : ℤ) - f (s+j).val|
    have hh : s+i+d = s+j := by rw [add_assoc, show i + d = j by exact add_sub_cancel _ _]
    rw [hh, gap_eq]
  have hb := h.2 d.val d.isLt
  change (Nat.beq d.val 0 || Nat.beq (3*shift n f d.val + 2) (n*(n+1)) ||
    Nat.beq (3*shift n f d.val) (n*(n+1)+4)) = true at hb
  simp only [Bool.or_eq_true, Nat.beq_eq, hd, false_or] at hb
  have hw : 3*(shift n f d.val : ℤ)+2 = (n : ℤ)*(n+1) ∨
      3*(shift n f d.val : ℤ) = (n : ℤ)*(n+1)+4 := by exact_mod_cast hb
  rw [eq] at hw
  have hl := (low_arith hn).1
  omega

end Cyclic
end Balance
