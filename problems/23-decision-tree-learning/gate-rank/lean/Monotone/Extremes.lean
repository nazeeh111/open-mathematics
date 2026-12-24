import Monotone.Uniform

/-! One extreme labeled input per leaf. We count the two polarities together
and allow tests to be repeated and leaves to be unreachable. -/
namespace CubeTree.Tree
open Finset
variable {I : Type}

def address (x : I → Bool) : Tree I → ℕ
| .leaf _ => 0
| .ask i a b => if x i then a.leaves + b.address x else a.address x

lemma in_range (t : Tree I) (x : I → Bool) : t.address x < t.leaves := by
  induction t with
  | leaf => exact Nat.zero_lt_succ _
  | ask i a b ha hb =>
    rw [address,leaves]
    split <;> omega

def mergeAt (v : Bool) (x y : I → Bool) : I → Bool :=
  fun i => if x i = y i then x i else !v

theorem same_leaf (t : Tree I) (x y : I → Bool) (v : Bool)
    (eq : t.address x = t.address y) :
    t.eval (mergeAt v x y) = t.eval x ∧ t.eval x = t.eval y := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | ask i a b ha hb =>
    have ax := a.in_range x
    have ay := a.in_range y
    rw [address,address] at eq
    rw [eval,eval,eval]
    cases hx : x i <;> cases hy : y i <;>
      simp only [hx,hy,mergeAt,ite_true,ite_false,Bool.false_eq_true,
        Nat.add_right_inj] at eq ⊢
    · exact ha eq
    · omega
    · omega
    · exact hb eq

def Below (v : Bool) (x y : I → Bool) : Prop := ∀ i, x i = v → y i = v

def Extreme (f : (I → Bool) → Bool) (x : I → Bool) : Prop :=
  ∀ y, Below (f x) y x → f y = f x → y = x

lemma down (v : Bool) (x y : I → Bool) :
    Below v (mergeAt v x y) x ∧ Below v (mergeAt v x y) y := by
  constructor <;> intro i h <;> unfold mergeAt at h <;> split at h
  · exact h
  · cases v <;> contradiction
  · rename_i e
    exact e.symm.trans h
  · cases v <;> contradiction

theorem injection (t : Tree I) {f : (I → Bool) → Bool}
    (ok : ∀ x, t.eval x = f x) {x y : I → Bool} (hx : Extreme f x) (hy : Extreme f y)
    (eq : t.address x = t.address y) : x = y := by
  obtain ⟨p,q⟩ := t.same_leaf x y (f x) eq
  simp only [ok] at p q
  obtain ⟨l,r⟩ := down (f x) x y
  exact (hx _ l p).symm.trans (hy _ (by rw [← q]; exact r) (p.trans q))

theorem count (t : Tree I) {f : (I → Bool) → Bool}
    (ok : ∀ x, t.eval x = f x) (examples : Finset (I → Bool))
    (all : ∀ x ∈ examples, Extreme f x) : examples.card ≤ t.leaves := by
  classical
  have h : examples.card ≤ (range t.leaves).card := by
    refine card_le_card_of_injOn (fun x => t.address x) ?_ ?_
    · intro x _
      exact mem_range.mpr (t.in_range x)
    · intro x hx y hy he
      exact t.injection ok (all x hx) (all y hy) he
  simpa only [card_range] using h

end CubeTree.Tree
