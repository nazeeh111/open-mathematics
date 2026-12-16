import PrimeTest
import ReducedChain
import Mirror

/-! Exhaust the numerical sieve, without assuming any of the previous
finite exclusions. The remaining cases are data, not axioms. -/
namespace RationalGolay.Three
open Finset
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
def bad : List ℕ := [3,7,11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,139,151,163,167,179,191,199,211,223,227,239,251]
def earlier : List ℕ := [34,50,58,68,74,82,106,116,122,130,136,146,148,164]
def classical : List (ℕ × ℕ) := [
  (1,0), (2,1), (4,2), (8,3), (10,4), (16,4),
  (20,5), (26,9), (32,5), (40,6), (52,10), (64,6),
  (80,7), (100,8), (104,11), (128,7), (160,8), (200,9),
  (208,12), (256,8), (260,13), (320,9), (400,10), (416,13),
  (512,9)]
def grid : List (ℕ × ℕ) := [
  (26,5), (52,6), (26,7), (104,7), (52,8), (178,8),
  (202,8), (208,8), (226,8), (232,8), (244,8), (250,8),
  (104,9), (170,9), (194,9), (212,9), (218,9), (260,9),
  (272,9), (290,9), (296,9), (314,9), (338,9), (356,9),
  (362,9), (386,9), (404,9), (410,9), (416,9), (452,9),
  (458,9), (464,9), (482,9), (488,9), (500,9)]

def covered (n s : ℕ) : Bool :=
  earlier.contains n || classical.any (fun z => z.1==n && decide (z.2≤s)) ||
  grid.contains (n,s)

def missing (n : ℕ) : Bool := bad.any fun p => n%p==0

def pass (n : ℕ) : Bool :=
  n==0 || (decide (1<n) && n%2 != 0) || missing n ||
  (List.range 10).all (fun s =>
    decide (2^s<n) || n%3 != (2^s)%3 || covered n s)

theorem checked : (List.range 513).all pass = true := by decide +kernel

theorem bad_primes : ∀ p, p ∈ bad → Nat.Prime p ∧ p%4=3 := by
  intro p hp
  simp only [bad,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma convert (m : ℕ) (f : ℕ → ℤ) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,ih,sum_range_succ]

lemma even {n : ℕ} (hn : 1<n) {x y : SignRow} (h : pair n x y) : n%2=0 := by
  apply Golay.even_length_of_complementary n hn x y h.1 h.2.1
  intro k hk kn
  unfold Golay.corr
  rw [convert,convert]
  exact h.2.2 k hk kn

lemma residueNat {n s : ℕ} (h : (n:F)=(-1:F)^s) : n%3=2^s%3 := by
  have eq : (n:F)=((2^s:ℕ):F) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,show (2:F) = -1 by decide]
    exact h
  have he:=congrArg ZMod.val eq
  simpa only [ZMod.val_natCast] using he

theorem numerical {n s : ℕ} {x y : SignRow} (hn : 0<n) (h : pair n x y)
    (hs : s≤9) (b : n≤2^s) (e : (n:F)=(-1:F)^s) :
    covered n s=true := by
  have nb : n<513 := by
    have sz : 2^s≤(2:ℕ)^9 := Nat.pow_le_pow_right (by decide) hs
    omega
  have good : missing n = false := by
    unfold missing
    rw [List.any_eq_false]
    intro p hp
    have hpr := bad_primes p hp
    letI : Fact (Nat.Prime p):=⟨hpr.1⟩
    have nd : n%p≠0 := fun z=>InertPrime.excluded h hn hpr.2 (Nat.dvd_of_mod_eq_zero z)
    simp [nd]
  have ev : (decide (1<n) && n%2 != 0)=false := by
    by_cases z:1<n
    · simp [even z h]
    · simp [z]
  have t:=List.all_eq_true.mp checked n (List.mem_range.mpr nb)
  simp only [pass,beq_eq_false_iff_ne.mpr hn.ne',ev,good,Bool.false_or] at t
  have v:=List.all_eq_true.mp t s (List.mem_range.mpr (by omega))
  simpa [not_lt.mpr b,residueNat e] using v

theorem from_lags {n : ℕ} {x y : SignRow} (h : pair (n+1) x y) :
    ∃ L : List ℚ, L.length=n ∧ run L=split (n+1) x y ∧ cost L=((n+1:ℕ):ℚ) ∧
    ∃ l : List F, List.Forall₂ Res L l ∧ word l=input (n+1) x y ∧
      (↑(n+1:ℕ) : F)=(-1:F)^active l ∧ n+1 ≤ 2^active l ∧
      (active l≤9 → covered (n+1) (active l)=true) := by
  obtain ⟨L,t,g,c,l,⟨r,w,e,b⟩,_⟩:=reduced_chain h
  exact ⟨L,t,g,c,l,r,w,e,b,fun hs=>numerical (Nat.succ_pos _) h hs b e⟩

#print axioms checked
#print axioms from_lags
end RationalGolay.Three
