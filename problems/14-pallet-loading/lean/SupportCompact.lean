import SupportCone
import SupportPositivePairs

/-! A count-independent binary bound. After the two positive tests
enforce the caps, neither orientation count exceeds the board area.
The quadratic bound on sign representatives then applies uniformly
to all requested totals. -/

namespace PalletLoading.Support

variable {W H a b k l n : ℕ}

def compactRadius (W H : ℕ) := 8*(signSize W H*signSize W H)
def compactBits (W H : ℕ) := 7+8*((W+H+1).log2+1)

private theorem size_pos (W H : ℕ) : 0<scaleSize W H := Nat.succ_pos _

private theorem size_le (W H : ℕ) : scaleSize W H ≤ signSize W H :=
  Nat.le_add_left _ _

private theorem room (W H : ℕ) : scaleSize W H ≤ compactRadius W H := by
  have h := (size_pos W H).trans_le (size_le W H)
  exact (size_le W H).trans ((Nat.le_mul_of_pos_right _ h).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0<8)))

theorem compact_representatives (W H : ℕ) : Represents W H (compactRadius W H) := by
  intro x y m hm
  have h := (size_pos W H).trans_le (size_le W H)
  have pos : 1≤(signSize W H:ℤ) := by omega
  have size : (compactRadius W H:ℤ)=8*((signSize W H:ℤ)*signSize W H) := by
    unfold compactRadius
    push_cast
    rfl
  obtain ⟨Z,V,M,zp,zu,vp,vu,mp,mu,s⟩ :=
    Rays.Cone.quadratic (x:=(x:ℤ)) (y:=(y:ℤ)) (m:=(m:ℤ))
      pos (by omega) (by omega) (by omega)
  refine ⟨Z.toNat,V.toNat,M.toNat,by omega,by omega,by omega,by omega,?_⟩
  rw [show (Z.toNat:ℤ)=Z by omega,show (V.toNat:ℤ)=V by omega,
    show (M.toNat:ℤ)=M by omega]
  exact s

private theorem magnitude (W H : ℕ) : compactRadius W H ≤ 72*(W+H+1)^8 := by
  let D := scaleSize W H
  let U := W+H+1
  have size : D≤U^2 := by
    calc
      _ = W*W+H*H+1*U := by unfold D U scaleSize; ring
      _ ≤ W*U+H*U+1*U := Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (show W≤U by unfold U; omega))
        (Nat.mul_le_mul_left _ (show H≤U by unfold U; omega))) le_rfl
      _ = U^2 := by unfold U; ring
  have small : signSize W H ≤ 3*U^4 := by
    calc
      _ ≤ 3*(D*D) := by
        have h : D≤D*D := Nat.le_mul_of_pos_right D (size_pos W H)
        change 2*(D*D)+D ≤ _
        omega
      _ ≤ 3*(U^2*U^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul size size)
      _ = 3*U^4 := by ring
  exact (Nat.mul_le_mul_left 8 (Nat.mul_le_mul small small)).trans (le_of_eq (by
    change 8*(3*U^4*(3*U^4))=72*U^8
    ring))

theorem compact_lt (W H : ℕ) : compactRadius W H < 2^(compactBits W H) := by
  let U := W+H+1
  have h : 0<U := Nat.succ_pos _
  have lim : U<2^(U.log2+1) := (Nat.log2_lt h.ne').mp (by omega)
  calc
    _ ≤ 72*U^8 := magnitude W H
    _ < 2^7*U^8 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos h)
    _ ≤ 2^7*(2^(U.log2+1))^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim.le _)
    _ = 2^(compactBits W H) := by
      rw [← pow_mul,Nat.mul_comm (U.log2+1) 8,← pow_add]
      rfl

/-- The same bounded tests suffice for every orientation split. -/
theorem compact_iff (ha : 0<a) (hb : 0<b) :
    Compatible W H a b k l ↔ ∀ p : Probe, p.Positive → p.Normal →
      p.FitsBits (compactBits W H) → p.Admits W H a b k l :=
  (compact_representatives W H).positive_iff (room W H) (compact_lt W H) ha hb

/-- Positive normalized witnesses for rejection by the modular family.
Each of the five entries of each witness fits in compactBits W H bits.
An accepted pair excludes RealPacks by verify_sound. -/
theorem compact_bits_iff (ha : 0<a) (hb : 0<b) :
    (∃ p q : Probe, p.Positive ∧ q.Positive ∧ p.Normal ∧ q.Normal ∧
      p.FitsBits (compactBits W H) ∧ q.FitsBits (compactBits W H) ∧
      verify W H a b n p q=true) ↔ ¬∃ k l, k+l=n ∧ Compatible W H a b k l :=
  (compact_representatives W H).positive_bits_iff (room W H) (compact_lt W H) ha hb

#print axioms compact_representatives
#print axioms compact_lt
#print axioms compact_iff
#print axioms compact_bits_iff
end PalletLoading.Support
