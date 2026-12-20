import Std

/-! Demaine–Morgan, Appendix A. True denotes north. A skipped ray
changes the unmatched balance. A matched ray requires balance zero.
The incoming balance is the left difference, the required final
balance is the right difference. -/
namespace Morgan.Rays

def sign (x : Bool) : Int := if x then 1 else -1

inductive Fits : List Bool → List Bool → Int → Int → Prop where
  | done {r} : Fits [] [] r r
  | skip {a b l r x} : Fits a b (l + sign x) r → Fits a (x :: b) l r
  | take {a b r x} : Fits a b 0 r → Fits (x :: a) (x :: b) 0 r

/-- If a future occurrence can be used, consume the current one and
skip the future one. This also handles the very last matched ray. -/
theorem exchange {a b : List Bool} {l r : Int} {x : Bool}
    (h : Fits (x :: a) b l r) : Fits a b (l - sign x) r := by
  induction b generalizing l with
  | nil => cases h
  | cons y b ih =>
    cases h with
    | skip p =>
      apply Fits.skip
      rw [show l - sign x + sign y = l + sign y - sign x by omega]
      exact ih p
    | take p =>
      apply Fits.skip
      rw [show 0 - sign x + sign x = 0 by omega]
      exact p

def scan : List Bool → List Bool → Int → Int → Bool
  | a, [], l, r => a.isEmpty && (l == r)
  | [], x :: b, l, r => scan [] b (l + sign x) r
  | y :: a, x :: b, l, r =>
    if y = x ∧ l = 0 then scan a b 0 r
    else scan (y :: a) b (l + sign x) r

theorem correct (a b : List Bool) (l r : Int) :
    scan a b l r = true ↔ Fits a b l r := by
  induction b generalizing a l with
  | nil =>
    constructor
    · simp only [scan,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq]
      rintro ⟨rfl,rfl⟩
      exact .done
    · intro h
      cases h
      simp [scan]
  | cons x b ih =>
    cases a with
    | nil =>
      rw [scan,ih]
      exact ⟨Fits.skip,fun h => by cases h with | skip p => exact p⟩
    | cons y a =>
      rw [scan]
      split
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        rw [ih]
        constructor
        · exact Fits.take
        · intro h
          cases h with
          | take p => exact p
          | skip p => simpa using exchange p
      · rename_i ne
        rw [ih]
        constructor
        · exact Fits.skip
        · intro h
          cases h with
          | skip p => exact p
          | take _ => exact False.elim (ne ⟨rfl,rfl⟩)

def balance (s : List Bool) := (s.map sign).sum

/-- A.2 through A.4 as ordered list cuts. Every ray in the upper
segment, including the final one, is required to match. -/
def Gaps : List Bool → List Bool → Int → Int → Prop
  | [], b, l, r => l + balance b = r
  | x :: a, b, l, r => ∃ u v, b = u ++ x :: v ∧ l + balance u = 0 ∧ Gaps a v 0 r

theorem gaps_iff (a b : List Bool) (l r : Int) : Fits a b l r ↔ Gaps a b l r := by
  constructor
  · intro h
    induction h with
    | done => simp [Gaps,balance]
    | @skip a b l r x _ ih =>
      cases a with
      | nil =>
        simp only [Gaps,balance,List.map_cons,List.sum_cons] at *
        omega
      | cons y a =>
        obtain ⟨u,v,e,h,g⟩ := ih
        refine ⟨x :: u,v,by simp [e],?_,g⟩
        simp only [balance,List.map_cons,List.sum_cons] at *
        omega
    | take _ ih => exact ⟨[],_,rfl,by simp [balance],ih⟩
  · have skipBlock (a b u : List Bool) (l : Int) (p : Fits a b (l + balance u) r) :
        Fits a (u ++ b) l r := by
      induction u generalizing l with
      | nil => simpa [balance] using p
      | cons x u ih =>
        apply Fits.skip
        apply ih
        simpa [balance,Int.add_assoc] using p
    induction a generalizing b l with
    | nil =>
      intro h
      rw [show b = b ++ [] by simp]
      apply skipBlock
      rw [show l + balance b = r from h]
      exact .done
    | cons x a ih =>
      rintro ⟨u,v,rfl,e,h⟩
      apply skipBlock
      rw [e]
      exact .take (ih _ _ h)

theorem greedy (a b : List Bool) (l r : Int) :
    scan a b l r = true ↔ Gaps a b l r := (correct a b l r).trans (gaps_iff a b l r)

example : scan [true] [false] 0 0 = false := by decide
example : scan [true] [false,true] 1 0 = true := by decide
example : scan [true] [true,false,true] 0 0 = true := by decide
example : scan [] [false] 1 0 = true := by decide
#print axioms greedy
end Morgan.Rays
