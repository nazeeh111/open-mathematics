import PeakReader
import PeakStream

/-! A reader and a verifier on five integers. The reader returns
an optional answer. Whenever it answers, existence of a short
accepted bit string is equivalent to an affirmative answer. -/
namespace PalletLoading.Central.Stream
open Binary

variable {A B a b n : ℕ}

def limit (A B : ℕ) := 5+52*(digits A+digits B)

def admits (A B a b n : ℕ) :=
  ∃ m≤limit A B, ∃ v : Bits m, check A B a b n v=true

theorem answer (ha : 0<a) (hb : 0<b) {r : Bool} (state : Reader.read A B a b n=some r) :
    (r=true ↔ RealPacks A B a b n) ∧ (r=true ↔ admits A B a b n) := by
  obtain ⟨d,Q,h,matched,ok⟩ := Reader.found ha hb state
  exact ⟨ok,ok.trans (decision h ha hb matched)⟩

theorem sizes : digits 2860598462502=42 ∧ digits 411563=19 := by
  have left : 2860598462502<2^42 := by decide
  have right : 411563<2^19 := by decide
  have a := (Nat.log2_lt (by decide : (2860598462502:ℕ)≠0)).mpr left
  have b := (Nat.log2_lt (by decide : (411563:ℕ)≠0)).mpr right
  have c : ¬2860598462502<2^41 := by decide
  have d : ¬411563<2^18 := by decide
  have x := mt (Nat.log2_lt (by decide : (2860598462502:ℕ)≠0)).mp c
  have y := mt (Nat.log2_lt (by decide : (411563:ℕ)≠0)).mp d
  unfold digits
  omega

theorem requested_iff (n : ℕ) :
    (∃ m≤3177, ∃ word : Bits m, check 2860598462502 411563 19 27438 n word=true) ↔
    n≤2258328796832 := by
  have h : Case 1444 104256814 := ⟨by decide,by decide,by decide⟩
  have e : Matches 2860598462502 411563 19 27438 1444 104256814 := by
    unfold Matches
    decide
  have bound := decision (n:=n) (a:=19) (b:=27438) h (by decide) (by decide) e
  rw [sizes.1,sizes.2] at bound
  exact bound.symm.trans (requested_exact _)

theorem requested_bits :
    ∃ m≤3177, ∃ word : Bits m, check 2860598462502 411563 19 27438 2258328796832 word=true :=
  (requested_iff _).mpr le_rfl

theorem no_word {m : ℕ} (word : Bits m) :
    check 2860598462502 411563 19 27438 2258328796833 word=false := by
  have no : check 2860598462502 411563 19 27438 2258328796833 word ≠ true :=
    fun h => requested_no (Stream.sound (a:=19) (b:=27438) (by decide) (by decide) h)
  exact Bool.eq_false_iff.mpr no

#print axioms answer
#print axioms sizes
#print axioms requested_iff
#print axioms requested_bits
#print axioms no_word
end PalletLoading.Central.Stream
