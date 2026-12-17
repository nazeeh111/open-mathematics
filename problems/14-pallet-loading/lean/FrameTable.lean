import Mathlib.Data.Nat.ModEq

/-! Small arithmetic witnesses for four disjoint arms.
Only ordinary kernel reduction is used. Each base-64 digit is a pair
of base-8 cut positions. The digit index is 3*r+t. -/
namespace PalletLoading.Regions

def yres (k t l : ℕ) := (k*l+t)%3
def allow (m k t l : ℕ) : Prop :=
  m ≤ 1 ∨ (l*yres k t l)%3 ≤ k ∧
    (l=1 ∧ m%3=2 ∧ yres k t l=2 → 5≤m ∧ 3≤k)

def armLoss (m k t l : ℕ) := (m*(yres k t l))%3

def works (q h l z r t x y : ℕ) : Prop :=
  let X := q-z-x
  let Y := h-z-y
  x+X+z=q ∧ y+Y+z=h ∧
  allow (x+z) y t l ∧ allow (y+z) X r l ∧
  allow (X+z) Y t l ∧ allow (Y+z) x r l ∧
  armLoss (x+z) y t l + armLoss (y+z) X r l +
    armLoss (X+z) Y t l + armLoss (Y+z) x r l ≤ 2

instance (m k t l : ℕ) : Decidable (allow m k t l) := by
  unfold allow
  infer_instance

instance (q h l z r t x y : ℕ) : Decidable (works q h l z r t x y) := by
  unfold works
  dsimp only
  infer_instance

private def code : ℕ → ℕ → ℕ → ℕ → ℕ
  | 5, 5, 1, 0 => 2540456288190464
  | 5, 5, 1, 1 => 5142564362069010
  | 5, 5, 2, 0 => 5210037083439104
  | 5, 5, 2, 1 => 5110686045242514
  | 5, 6, 1, 0 => 2541014636036096
  | 5, 6, 1, 1 => 9363589501059072
  | 5, 6, 2, 0 => 5245780323467264
  | 5, 6, 2, 1 => 5110685900014096
  | 5, 7, 1, 0 => 13589465819774976
  | 5, 7, 1, 1 => 4863150969652224
  | 5, 7, 2, 0 => 5281523175522304
  | 5, 7, 2, 1 => 5110686036296192
  | 6, 5, 1, 0 => 2540456420311040
  | 6, 5, 1, 1 => 2608129938359296
  | 6, 5, 2, 0 => 7466235327414272
  | 6, 5, 2, 1 => 5111235645603840
  | 6, 6, 1, 0 => 7721899618467840
  | 6, 6, 1, 1 => 2608121344754688
  | 6, 6, 2, 0 => 7721899618467840
  | 6, 6, 2, 1 => 5111785411641344
  | 6, 7, 1, 0 => 13518547720339456
  | 6, 7, 1, 1 => 2608129942553600
  | 6, 7, 2, 0 => 5280973419708416
  | 6, 7, 2, 1 => 5149031357808640
  | 7, 5, 1, 0 => 9014357130215424
  | 7, 5, 1, 1 => 2608129938818048
  | 7, 5, 2, 0 => 5113280446070784
  | 7, 5, 2, 1 => 5148000565657600
  | 7, 6, 1, 0 => 11266738914066432
  | 7, 6, 1, 1 => 2608129934655488
  | 7, 6, 2, 0 => 5113830338199552
  | 7, 6, 2, 1 => 5111785411576320
  | 7, 7, 1, 0 => 13519097073500160
  | 7, 7, 1, 1 => 2608129942519808
  | 7, 7, 2, 0 => 5281505997750272
  | 7, 7, 2, 1 => 5149100089573376
  | _, _, _, _ => 0

private def test (q h : ℕ) (l z : Fin 2) (r t : Fin 3) :=
  let u := code q h (l.val+1) z.val / 64^(3*r.val+t.val)
  works q h (l.val+1) z.val r.val t.val (u%8) (u/8%8)

private instance (q h : ℕ) (l z : Fin 2) (r t : Fin 3) :
    Decidable (test q h l z r t) := by
  unfold test
  dsimp only
  infer_instance

private theorem check55 : ∀ l z r t, test 5 5 l z r t := by decide
private theorem check56 : ∀ l z r t, test 5 6 l z r t := by decide
private theorem check57 : ∀ l z r t, test 5 7 l z r t := by decide
private theorem check65 : ∀ l z r t, test 6 5 l z r t := by decide
private theorem check66 : ∀ l z r t, test 6 6 l z r t := by decide
private theorem check67 : ∀ l z r t, test 6 7 l z r t := by decide
private theorem check75 : ∀ l z r t, test 7 5 l z r t := by decide
private theorem check76 : ∀ l z r t, test 7 6 l z r t := by decide
private theorem check77 : ∀ l z r t, test 7 7 l z r t := by decide

/-- Every residue choice of both signs has a verified split. -/
theorem cuts {q h l z r t : ℕ} (q0 : 5≤q) (q1 : q≤7) (h0 : 5≤h) (h1 : h≤7)
    (l0 : 1≤l) (l1 : l≤2) (ez : z≤1) (hr : r<3) (ht : t<3) :
    ∃ x y, works q h l z r t x y := by
  have c : ∀ i j k m, test q h i j k m := by
    have e : q=5 ∨ q=6 ∨ q=7 := by omega
    have f : h=5 ∨ h=6 ∨ h=7 := by omega
    rcases e with u|u|u <;> rcases f with v|v|v <;> subst q <;> subst h
    · exact check55
    · exact check56
    · exact check57
    · exact check65
    · exact check66
    · exact check67
    · exact check75
    · exact check76
    · exact check77
  have result := c ⟨l-1,by omega⟩ ⟨z,by omega⟩ ⟨r,hr⟩ ⟨t,ht⟩
  dsimp only [test] at result
  rw [Nat.sub_add_cancel l0] at result
  exact ⟨_,_,result⟩

#print axioms cuts
end PalletLoading.Regions
