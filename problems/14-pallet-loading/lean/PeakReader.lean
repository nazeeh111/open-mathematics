import PeakOptimal

/-! A partial decision procedure. A match tests only arithmetic
on the five original inputs. It recovers the parameters without
search, including when both walls are transposed or have unused
remainders after division by the common tile factor. -/
namespace PalletLoading.Central.Reader

variable {A B a c d Q n : ℕ}

def recover (A B a c : ℕ) : ℕ × ℕ :=
  let g := a.gcd c
  let long := max (a/g) (c/g)
  let wide := max (A/g) (B/g)
  (long/19,(wide+30)/long)

def recognized (A B a c d Q : ℕ) :=
  3≤d ∧ 128≤Q ∧ Q%19=14 ∧ Matches A B a c d Q

instance (A B a c d Q : ℕ) : Decidable (recognized A B a c d Q) := by
  unfold recognized Matches
  infer_instance

theorem recovered (h : Case d Q) (matched : Matches A B a c d Q) :
    recover A B a c=(d,Q) := by
  let g := a.gcd c
  have sb : 59≤side d := by have := h.size; unfold side; omega
  have big : 128*side d≤Q*side d := Nat.mul_le_mul_right _ h.wide
  have spread : roof d≤wall d Q := by unfold wall roof; omega
  have width : max (A/g) (B/g)=wall d Q := by
    rcases matched.1 with ⟨x,y⟩|⟨x,y⟩ <;> unfold g <;> omega
  have length : max (a/g) (c/g)=side d := by
    rcases matched.2 with ⟨x,y⟩|⟨x,y⟩ <;> unfold g <;> omega
  change (max (a/g) (c/g)/19,(max (A/g) (B/g)+30)/max (a/g) (c/g))=(d,Q)
  rw [width,length,show wall d Q+30=Q*side d by unfold wall;omega,
    Nat.mul_div_cancel _ (by omega : 0<side d)]
  unfold side
  congr 1
  omega

def read (A B a c n : ℕ) : Option Bool :=
  let z := recover A B a c
  if recognized A B a c z.1 z.2 then some (decide (n≤allowance z.1 z.2))
  else none

theorem result (h : Case d Q) (matched : Matches A B a c d Q) :
    read A B a c n=some (decide (n≤allowance d Q)) := by
  have ok : recognized A B a c d Q := ⟨h.size,h.wide,h.residue,matched⟩
  simp [read,recovered h matched,ok]

theorem found (ha : 0<a) (hc : 0<c) {b : Bool} (yes : read A B a c n=some b) :
    ∃ d Q,Case d Q ∧ Matches A B a c d Q ∧ (b=true ↔ RealPacks A B a c n) := by
  let z := recover A B a c
  by_cases ok : recognized A B a c z.1 z.2
  · have h : Case z.1 z.2 := ⟨ok.1,ok.2.1,ok.2.2.1⟩
    have m := ok.2.2.2
    refine ⟨_,_,h,m,?_⟩
    rw [result h m] at yes
    rw [← Option.some.inj yes,decide_eq_true_eq,original_iff h ha hc m]
  · have no : read A B a c n=none := if_neg ok
    rw [no] at yes
    contradiction

theorem scope :
    read A B a c n ≠ none ↔ ∃ d Q,Case d Q ∧ Matches A B a c d Q := by
  constructor
  · intro active
    let z := recover A B a c
    by_cases ok : recognized A B a c z.1 z.2
    · exact ⟨_,_,⟨ok.1,ok.2.1,ok.2.2.1⟩,ok.2.2.2⟩
    exact False.elim (active (if_neg ok))
  · rintro ⟨d,Q,h,t⟩
    rw [result h t]
    exact Option.some_ne_none _

theorem original_no : read 2860598462502 411563 19 27438 2258328796833=some false := by
  decide

theorem original_yes : read 2860598462502 411563 19 27438 2258328796832=some true := by
  decide

#print axioms recovered
#print axioms result
#print axioms found
#print axioms scope
#print axioms original_no
#print axioms original_yes
end PalletLoading.Central.Reader
