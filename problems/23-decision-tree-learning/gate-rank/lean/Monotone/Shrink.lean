import Monotone.Extremes

/-! Scanning each bit once suffices to obtain an extreme counterexample.
A bounded number of these updates works against *any* sequence of increasing
hypotheses which fit the examples so far. -/
namespace CubeTree.Tree
open Function Finset
variable {I : Type}

def Up (f : (I → Bool) → Bool) :=
  ∀ (x y : I → Bool), (∀ i, x i ≤ y i) → f x ≤ f y

lemma upward {f : (I → Bool) → Bool} (inc : Up f)
    {v : Bool} {x y : I → Bool} (le : Below v x y) (label : f x = v) :
    f y = v := by
  cases v with
  | true =>
    have h : ∀ i, x i ≤ y i := by
      intro i
      cases hi : x i with
      | false => exact Bool.false_le _
      | true => rw [le i hi]
    have := inc x y h
    rw [label] at this
    cases e : f y <;> rw [e] at this
    · exact (by decide : ¬ true ≤ false) this |>.elim
  | false =>
    have h : ∀ i, y i ≤ x i := by
      intro i
      cases hi : x i with
      | true => exact Bool.le_true _
      | false => rw [le i hi]
    have := inc y x h
    rw [label] at this
    cases e : f y <;> rw [e] at this
    · exact (by decide : ¬ true ≤ false) this |>.elim

lemma Below.trans {v : Bool} {x y z : I → Bool} (a : Below v x y) (b : Below v y z) :
    Below v x z := fun i h => b i (a i h)

variable [DecidableEq I]
def drop (v : Bool) (i : I) (x : I → Bool) := update x i (!v)
def tryDrop (f : (I → Bool) → Bool) (v : Bool) (i : I) (x : I → Bool) :=
  if f (drop v i x) = v then drop v i x else x

def shrink (f : (I → Bool) → Bool) (v : Bool) :
    List I → (I → Bool) → (I → Bool)
| [], x => x
| i :: is, x => shrink f v is (tryDrop f v i x)

def MinimalOn (f : (I → Bool) → Bool) (v : Bool) (is : List I) (x : I → Bool) :=
  ∀ i ∈ is, x i = v → f (drop v i x) ≠ v

variable {f g : (I → Bool) → Bool} {v : Bool} {x y : I → Bool}

lemma drop_le (i : I) : Below v (drop v i x) x := by
  intro j h
  by_cases e : j = i
  · subst j; cases v <;> simp [drop] at h
  · simpa [drop,e] using h

lemma below_drop {i : I} (h : Below v y x) (miss : y i ≠ v) :
    Below v y (drop v i x) := by
  intro j hj
  have ne : j ≠ i := by rintro rfl; contradiction
  simpa [drop,ne] using h j hj

lemma drop_mono (i : I) (h : Below v y x) : Below v (drop v i y) (drop v i x) := by
  exact below_drop ((drop_le i).trans h) (by cases v <;> simp [drop])

theorem scan (inc : Up f) (is : List I) (hx : f x = v) :
    let r := shrink f v is x
    Below v r x ∧ f r = v ∧ MinimalOn f v is r := by
  induction is generalizing x with
  | nil =>
    exact ⟨fun _ h => h, hx, by simp [MinimalOn]⟩
  | cons i is ih =>
    let u := tryDrop f v i x
    have ur : f u = v := by
      dsimp [u,tryDrop]; split <;> assumption
    have ux : Below v u x := by
      dsimp [u,tryDrop]; split
      · exact drop_le i
      · exact fun _ h => h
    obtain ⟨l,r,minimal⟩ := ih ur
    refine ⟨l.trans ux,r,?_⟩
    intro j hj hold same
    rcases List.mem_cons.mp hj with e | mem
    · subst j
      have eq := upward inc (drop_mono i (l.trans ux)) same
      have kept := l i hold
      dsimp [u,tryDrop] at kept
      rw [if_pos eq] at kept
      cases v <;> simp [drop] at kept
    · exact minimal j mem hold same

theorem extremes_iff (inc : Up f) (is : List I) (all : ∀ i, i ∈ is) (hx : f x = v) :
    Extreme f x ↔ MinimalOn f v is x := by
  constructor
  · intro ex i _ hold same
    have eq := ex _ (by rw [hx]; exact drop_le i) (same.trans hx.symm)
    have clash := congrFun eq i
    rw [hold] at clash
    cases v <;> simp [drop] at clash
  · intro min y le eq
    rw [hx] at le eq
    funext i
    have h : x i = v → y i = v := by
      intro hi
      by_contra notSame
      exact min i (all i) hi (upward inc (below_drop le notSame) eq)
    have t := le i
    cases he : x i <;> cases hy : y i <;> cases v <;> simp_all

theorem counterexample (ifn : Up f) (ign : Up g)
    (is : List I) (all : ∀ i, i ∈ is) (bad : f x ≠ g x) :
    let y := shrink f (f x) is x
    Extreme f y ∧ f y ≠ g y := by
  obtain ⟨l,r,mn⟩ := scan (x:=x) ifn is rfl
  refine ⟨(extremes_iff ifn is all r).mpr mn,?_⟩
  intro eq
  exact bad (upward ign l (eq.symm.trans r)).symm

end CubeTree.Tree
