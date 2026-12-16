import IntegralSupport
import ModularOdd

/-! Encode the original binary words in the Laurent ring. -/
namespace GolayDivision
open Finset
open scoped Pointwise
set_option maxHeartbeats 3000000
set_option Elab.async false
noncomputable section

def sites (n : ℕ) : Finset ℤ := (range n).image (fun i : ℕ => (i:ℤ))

@[simp] theorem mem_sites {i : ℤ} {n : ℕ} :
    i ∈ sites n ↔ 0≤i ∧ i<n := by
  simp only [sites,mem_image,mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h; exact ⟨i.toNat,by omega,by omega⟩

@[simp] theorem card_sites (n : ℕ) : (sites n).card=n := by
  rw [sites,card_image_of_injective _ (by intro i j eq; change (i:ℤ)=(j:ℤ) at eq; omega),card_range]

def word (n : ℕ) (x : Golay.Row) : R :=
  Finsupp.onFinset (sites n) (fun i => if i∈sites n then x i.toNat else 0)
    (fun i hi => by by_contra h; simp [h] at hi)

theorem word_at (n : ℕ) (x : Golay.Row) (i : ℤ) :
    word n x i = if i∈sites n then x i.toNat else 0 := rfl

@[simp] theorem word_at_nat {i n : ℕ} (x : Golay.Row) (hi : i<n) :
    word n x i=x i := by
  simp [word_at,hi]

lemma binary_word {n : ℕ} {x : Golay.Row} (hx : Golay.binary n x) :
    ternary (word n x) ∧ (word n x).support=sites n := by
  constructor
  · intro i
    rw [word_at]
    by_cases h : i∈sites n
    · rw [if_pos h]
      rw [mem_sites] at h
      have v:=hx i.toNat (by omega)
      omega
    · rw [if_neg h];omega
  · ext i
    rw [Finsupp.mem_support_iff,word_at]
    by_cases h : i∈sites n
    · rw [if_pos h]
      refine iff_of_true ?_ h
      rw [mem_sites] at h
      have v:=hx i.toNat (by omega)
      omega
    · simp [h]

theorem word_starter {n : ℕ} (hn : 0<n) {x : Golay.Row} (hx : Golay.binary n x) :
    starter (word n x) := by
  refine ⟨?_,?_⟩
  · simpa [word_at,hn] using hx 0 hn
  · rw [(binary_word hx).2]
    exact fun _ h => (mem_sites.mp h).1

theorem coeff_corr {n : ℕ} {x : Golay.Row} (hx : Golay.binary n x) (k : ℕ) :
    (rev (word n x)*word n x) (k:ℤ) = GapFold.corr x n k := by
  rw [revDot,(binary_word hx).2,sites,sum_image (by intro a _ b _ eq;omega)]
  unfold GapFold.corr
  rw [←sum_subset (s₁:=range (n-k)) (s₂:=range n)
       (range_mono (Nat.sub_le n k)) (f:=fun i : ℕ =>
         word n x (i:ℤ)*word n x ((k:ℤ)+(i:ℤ))) ?_]
  · refine sum_congr rfl fun i hi => ?_
    have h:=mem_range.mp hi
    rw [word_at_nat x (by omega), show (k:ℤ)+(i:ℤ)=((i+k:ℕ):ℤ) by omega,
      word_at_nat x (by omega)]
  · intro i _ hi
    rw [mem_range] at hi
    dsimp only
    rw [word_at n x ((k:ℤ)+i), if_neg (by rw [mem_sites];omega), mul_zero]

theorem gram_word {n : ℕ} {x y : Golay.Row} (hx : Golay.binary n x)
    (hy : Golay.binary n y) (hc : Golay.complementary n x y) :
    word n x*rev (word n x)+word n y*rev (word n y)=((2*n:ℕ):R) := by
  let a:=word n x*rev (word n x)+word n y*rev (word n y)
  let b:=((2*n:ℕ):R)
  have e (k : ℕ) : a k=b k := by
    change (word n x*rev (word n x)) (k:ℤ)+(word n y*rev (word n y)) (k:ℤ)=((2*n:ℕ):R) (k:ℤ)
    rw [mul_comm (word n x), mul_comm (word n y), coeff_corr hx,coeff_corr hy,
      AddMonoidAlgebra.natCast_def]
    change _=(Finsupp.single 0 ((2*n:ℕ):ℤ) : R) (k:ℤ)
    by_cases h : k=0
    · subst k
      rw [LengthModulus.zero_lag hx, LengthModulus.zero_lag hy,Nat.cast_zero,
        Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne (by omega),LengthModulus.bridge,LengthModulus.bridge]
      by_cases lt : k<n
      · exact hc k (by omega) lt
      · simp [Golay.corr,show n-k=0 by omega]
  have sym : rev a=a := by
    simp only [a,map_add,map_mul,double_rev];ring
  have syb : rev b=b := by exact map_natCast rev (2*n)
  change a=b
  ext i
  by_cases h : 0≤i
  · simpa [Int.toNat_of_nonneg h] using e i.toNat
  · rw [←sym,←syb,rev_apply,rev_apply]
    simpa [Int.toNat_of_nonneg (show 0≤-i by omega)] using e (-i).toNat

#print axioms gram_word
end
end GolayDivision
