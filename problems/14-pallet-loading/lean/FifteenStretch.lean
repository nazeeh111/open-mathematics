import FifteenRealCuts
import FifteenGrid

/-! Transport by a superadditive coordinate map. The same map is
used on both axes and therefore preserves the two orientation counts,
a guillotine tree and any given number of arbitrary grids. -/

namespace PalletLoading.Support.Sampling.Profile.Fifteen
open AxisChange Finset Progression

structure Stretch (a b A B : ℕ) (f : ℕ → ℕ) : Prop where
  left : A≤f a
  right : B≤f b
  join : ∀ x y, f x+f y≤f (x+y)

variable {W H a b A B k l n x y : ℕ} {f : ℕ → ℕ} {o : Bool}

theorem Stretch.swap (s : Stretch a b A B f) : Stretch b a B A f :=
  ⟨s.right,s.left,s.join⟩

theorem Stretch.mono (s : Stretch a b A B f) (h : x≤y) : f x≤f y := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
  rw [e]
  exact (Nat.le_add_right _ _).trans (s.join x d)

theorem Stretch.side (s : Stretch a b A B f) (o : Bool) :
    size A B o≤f (size a b o) := by
  cases o
  · exact s.right
  · exact s.left

theorem Stretch.segment (s : Stretch a b A B f) (h : x+size a b o≤y) :
    f x+size A B o≤f y :=
  (Nat.add_le_add_left (s.side o) _).trans ((s.join x _).trans (s.mono h))

theorem Stretch.copies (s : Stretch a b A B f) (n x : ℕ) : n*f x≤f (n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (s.join _ _)

theorem Stretch.profile (s : Stretch a b A B f) (h : x*a+y*b≤W) :
    x*A+y*B≤f W :=
  (Nat.add_le_add ((Nat.mul_le_mul_left x s.left).trans (s.copies _ _))
    ((Nat.mul_le_mul_left y s.right).trans (s.copies _ _))).trans
    ((s.join _ _).trans (s.mono h))

theorem Stretch.real (s : Stretch a b A B f) (p : RealSplit W H a b k l) :
    RealSplit (f W) (f H) A B k l := by
  obtain ⟨o,hor,ver,x,y,inside,apart⟩ := real_split_iff.mp p
  apply real_split_iff.mpr
  refine ⟨o,hor,ver,f ∘ x,f ∘ y,fun i =>
    ⟨s.segment (inside i).1,s.swap.segment (inside i).2⟩,?_⟩
  intro i j ne
  rcases apart i j ne with h|h|h|h
  · exact Or.inl (s.segment h)
  · exact Or.inr (Or.inl (s.segment h))
  · exact Or.inr (Or.inr (Or.inl (s.swap.segment h)))
  · exact Or.inr (Or.inr (Or.inr (s.swap.segment h)))

theorem Stretch.cuts (s : Stretch a b A B f) (p : Cuts a b W H k l) :
    Cuts A B (f W) (f H) k l := by
  induction p with
  | empty _ _ => exact .empty _ _
  | hor => exact Cuts.hor.pad s.right s.left
  | ver => exact Cuts.ver.pad s.left s.right
  | beside _ _ x y => exact (x.beside y).pad (s.join _ _) le_rfl
  | above _ _ x y => exact (x.above y).pad le_rfl (s.join _ _)

theorem Stretch.tree (s : Stretch a b A B f) (p : Guillotine W H a b k l) :
    Guillotine (f W) (f H) A B k l :=
  guillotine_iff.mpr (s.cuts (guillotine_iff.mp p))

def Block.map (f : ℕ → ℕ) (z : Block) : Block := {z with x:=f z.x,y:=f z.y}

private theorem Stretch.box (s : Stretch a b A B f) (z : Block) :
    (z.map f).right A B≤f (z.right a b) ∧ (z.map f).top A B≤f (z.top a b) := by
  constructor
  · exact (Nat.add_le_add_left ((Nat.mul_le_mul_left z.cols (s.side z.turned)).trans
      (s.copies _ _)) (f z.x)).trans (s.join _ _)
  · exact (Nat.add_le_add_left ((Nat.mul_le_mul_left z.rows (s.swap.side z.turned)).trans
      (s.copies _ _)) (f z.y)).trans (s.join _ _)

theorem Stretch.layout (s : Stretch a b A B f) {z : Fin n → Block}
    (p : Layout W H a b k l z) : Layout (f W) (f H) A B k l (Block.map f ∘ z) := by
  refine ⟨p.h,p.v,?_,?_⟩
  · intro i
    exact ⟨(s.box _).1.trans (s.mono (p.inside i).1),(s.box _).2.trans (s.mono (p.inside i).2)⟩
  · intro i j ne
    rcases p.apart i j ne with h|h|h|h
    · exact Or.inl ((s.box (z i)).1.trans (s.mono h))
    · exact Or.inr (Or.inl ((s.box (z j)).1.trans (s.mono h)))
    · exact Or.inr (Or.inr (Or.inl ((s.box (z i)).2.trans (s.mono h))))
    · exact Or.inr (Or.inr (Or.inr ((s.box (z j)).2.trans (s.mono h))))

#print axioms Stretch.profile
#print axioms Stretch.real
#print axioms Stretch.tree
#print axioms Stretch.layout
end PalletLoading.Support.Sampling.Profile.Fifteen
