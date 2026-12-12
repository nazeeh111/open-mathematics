import Ranks
import Williams
import Counting

/-! # A Latin square from a multiplication table with compressed ranks

The representatives of the nonzero residues are 1,...,n. For each
fixed row, another row is indexed by the multiplier relating it to
the first. All distances are ordinary distances in the final ranks.
-/

namespace Balance.Prime
open Finset Interval Fold
variable {n b : ℕ}

lemma unit_nat {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (ht : a < p) :
    InvertibleSlope p a := by
  have hh := Nat.gcd_eq_gcd_ab p a
  rw [(Nat.coprime_of_lt_prime ha ht hp).gcd_eq_one, Nat.cast_one] at hh
  refine ⟨Nat.gcdB p a,?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨Nat.gcdA p a, by linarith⟩

lemma two_unit (hp : (n+1).Prime) (hn : 2 ≤ n) : InvertibleSlope (n+1) 2 := by
  simpa using unit_nat (a := 2) hp (by decide) (by omega)

lemma mul_assoc_mod (hp : (n+1).Prime) (a x y : Fin n) :
    multiply hp (multiply hp a x) y = multiply hp a (multiply hp x y) := by
  apply Fin.ext
  apply Nat.add_right_cancel (m := 1)
  simp only [mul_val, value, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

lemma mul_ident (hp : (n+1).Prime) (c r : Fin n) :
    multiply hp c r = r ↔ c.val = 0 := by
  let u : Fin n := ⟨0,by have := r.isLt; omega⟩
  have he : multiply hp r u = r := by
    apply Fin.ext
    have hh := mul_val hp r u
    change (multiply hp r u).val+1 = (r.val+1)*1 % (n+1) at hh
    rw [mul_one, Nat.mod_eq_of_lt (by omega)] at hh
    omega
  rw [mul_commuted hp c r]
  constructor
  · intro h
    have e := (mul_bij hp r).injective (h.trans he.symm)
    exact congrArg Fin.val e
  · intro h
    rw [show c = u from Fin.ext h, he]

noncomputable def rowPerm (hp : (n+1).Prime) (r : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (multiply hp r) (mul_bij hp r)

noncomputable def design (hp : (n+1).Prime) (hb : 2*b ≤ n) : Layout n where
  pos r := (rowPerm hp r).trans (ranks hb)
  col s := by
    change Function.Bijective (fun r => ranks hb (multiply hp r s))
    simp_rw [fun r => mul_commuted hp r s]
    exact (ranks hb).bijective.comp (mul_bij hp s)

lemma position (hp : (n+1).Prime) (hb : 2*b ≤ n) (r s : Fin n) :
    2*(((design hp hb).pos r s).val:ℤ)+1 = compressed b (multiply hp r s).succ :=
  ranks_spec hb (multiply hp r s)

lemma stretch_for (hp : (n+1).Prime) (c i : Fin n) (a : ℤ)
    (ha : a ≡ (↑(c.val+1:ℕ) : ℤ) [ZMOD (↑(n+1:ℕ):ℤ)]) :
    stretch a i.succ = (multiply hp c i).succ := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [stretch, residue_val, Fin.val_succ, Fin.val_succ, mul_val, value,
      Int.natCast_emod, Nat.cast_mul]
  exact ha.mul_right _

theorem specified (hp : (n+1).Prime) (hb : 2*b ≤ n) (r c : Fin n) (a : ℤ)
    (ha : a ≡ (↑(c.val+1:ℕ) : ℤ) [ZMOD (↑(n+1:ℕ):ℤ)]) :
    Paired (design hp hb) r (multiply hp c r) b a (rowPerm hp r).symm := by
  intro i
  have e : multiply hp r ((rowPerm hp r).symm i) = i :=
    (rowPerm hp r).apply_symm_apply i
  rw [position, position, mul_assoc_mod, e, stretch_for hp c i a ha]
  exact ⟨rfl,rfl⟩

theorem not_optimal (hp : (n+1).Prime) (hb : 2*b ≤ n) (hn : n % 6 = 4)
    (large : 16 ≤ n) :
    (design hp hb).imbalance ≠ 4*(n:ℚ)*(n-1)/9 := by
  let r : Fin n := ⟨0,by omega⟩
  let c : Fin n := ⟨1,by omega⟩
  let t : Fin n := ⟨n-1,by omega⟩
  have neg : (-1:ℤ) ≡ (↑(t.val+1:ℕ) : ℤ) [ZMOD (↑(n+1:ℕ):ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨1, by unfold t; dsimp; omega⟩
  exact no_williams (design hp hb) hn large b hb r _ _
    (fun e => by have hh := (mul_ident hp c r).mp e.symm; unfold c at hh; simp at hh)
    (fun e => by have hh := (mul_ident hp t r).mp e.symm; unfold t at hh; dsimp at hh; omega)
    _ (specified hp hb r c 2 (Int.ModEq.refl _)) (specified hp hb r t (-1) neg)

end Balance.Prime
