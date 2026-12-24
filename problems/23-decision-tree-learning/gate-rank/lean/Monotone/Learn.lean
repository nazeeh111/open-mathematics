import Monotone.Verify

/-! A bounded query loop, parameterized by a consistent builder together
with its capped list of extremal inputs. The verifier tests a superset of
the necessary neighbors. We pass a list of all coordinates explicitly. -/
namespace CubeTree.Tree
open Finset

structure Offer (I : Type) where
  hyp : (I → Bool) → Bool
  points : List (I → Bool)

variable {I : Type} [DecidableEq I]

def sites (is : List I) (a : Offer I) :=
  a.points.flatMap fun x => x :: is.map (fun i => drop (a.hyp x) i x)

def mismatch (f g : (I → Bool) → Bool) : List (I → Bool) → Option (I → Bool)
| [] => none
| y :: ys => if f y = g y then mismatch f g ys else some y

omit [DecidableEq I] in
lemma mismatch_ok {f g : (I → Bool) → Bool} {ys : List (I → Bool)}
    (ok : mismatch f g ys = none) (x : I → Bool) (h : x ∈ ys) : f x = g x := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    rw [mismatch] at ok
    split at ok
    · rcases List.mem_cons.mp h with e|e
      · rw [e]; assumption
      · exact ih ok e
    · contradiction

omit [DecidableEq I] in
lemma mismatch_bad {f g : (I → Bool) → Bool} {ys : List (I → Bool)} {x : I → Bool}
    (bad : mismatch f g ys = some x) : f x ≠ g x := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    rw [mismatch] at bad
    split at bad
    · exact ih bad
    · have e := Option.some.inj bad
      rw [← e]; assumption

abbrev Builder (I : Type) := List (I → Bool) → Offer I

def learn (is : List I) (f : (I → Bool) → Bool) (build : Builder I) :
    ℕ → List (I → Bool) → ((I → Bool) → Bool)
| 0, xs => (build xs).hyp
| fuel+1, xs =>
    let a := build xs
    match mismatch f a.hyp (sites is a) with
    | none => a.hyp
    | some x => learn is f build fuel (shrink f (f x) is x :: xs)

variable [Fintype I] {t : Tree I} {s : ℕ} {is : List I} {f : (I → Bool) → Bool}

def SoundBuilder (f : (I → Bool) → Bool) (s : ℕ) (build : Builder I) : Prop :=
  ∀ xs, (∀ x ∈ xs, Extreme f x) →
    Up (build xs).hyp ∧ Fits f (build xs).hyp xs.toFinset ∧
      Capped (build xs).hyp (build xs).points.toFinset s

theorem query_success (ifn : Up f) (ok : ∀ x, t.eval x = f x)
    (size : t.leaves ≤ s) (all : ∀ i, i ∈ is) (a : Offer I)
    (ig : Up a.hyp) (p : Capped a.hyp a.points.toFinset s)
    (yes : mismatch f a.hyp (sites is a) = none) : f = a.hyp := by
  apply verified ifn ig ok size p
  intro x hx
  have h : x ∈ a.points := List.mem_toFinset.mp hx
  by_contra bad
  rcases failed ig p hx bad with miss | ⟨i,_,miss⟩
  · exact miss (mismatch_ok yes x (List.mem_flatMap.mpr ⟨x,h,List.mem_cons_self⟩))
  · exact miss (mismatch_ok yes _ (List.mem_flatMap.mpr ⟨x,h,
      List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,all i,rfl⟩))⟩))

theorem bounded (ifn : Up f) (ok : ∀ x, t.eval x = f x) (size : t.leaves ≤ s)
    (all : ∀ i, i ∈ is) {build : Builder I} (sound : SoundBuilder f s build)
    (fuel : ℕ) (xs : List (I → Bool))
    (valid : ∀ x ∈ xs, Extreme f x)
    (enough : s ≤ fuel + xs.toFinset.card) :
    learn is f build fuel xs = f := by
  induction fuel generalizing xs with
  | zero =>
    obtain ⟨ig,fit,_⟩ := sound xs valid
    have good : ∀ x ∈ xs.toFinset, Extreme f x := by simpa using valid
    rw [learn]
    funext x
    by_contra miss
    obtain ⟨_,_,_,low⟩ := progress ifn ig ok size good fit (Ne.symm miss)
    omega
  | succ n ih =>
    obtain ⟨ig,fit,ps⟩ := sound xs valid
    rw [learn]
    split
    · rename_i yes
      exact (query_success ifn ok size all (build xs) ig ps yes).symm
    · rename_i x miss
      have wrong := mismatch_bad miss
      have h := counterexample ifn ig is all wrong
      let y := shrink f (f x) is x
      have fresh : y ∉ xs.toFinset := fun e => h.2 (fit _ e)
      refine ih _ ?_ ?_
      · intro z hz
        rcases List.mem_cons.mp hz with e|e
        · subst z; exact h.1
        · exact valid _ e
      · rw [List.toFinset_cons,card_insert_of_not_mem fresh]
        omega

theorem exact_loop (ifn : Up f) (ok : ∀ x, t.eval x = f x) (size : t.leaves ≤ s)
    (all : ∀ i, i ∈ is) {build : Builder I} (sound : SoundBuilder f s build) :
    learn is f build s [] = f :=
  bounded ifn ok size all sound s [] (by simp) (by simp)

end CubeTree.Tree
