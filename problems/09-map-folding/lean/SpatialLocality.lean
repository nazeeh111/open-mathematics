import Std

namespace MapFolding.SpatialLocality

def Incomparable (lt : α → α → Prop) (x y : α) := x ≠ y ∧ ¬lt x y ∧ ¬lt y x

inductive Path (lt : α → α → Prop) (col : α → Nat) : α → List α → α → Prop
  | stop (a) : Path lt col a [] a
  | step {a b c tail} : lt a b → col a ≤ col b+1 → col b ≤ col a+1 →
      Path lt col b tail c → Path lt col a (b::tail) c

private theorem path_spans {col : α → Nat} {lt : α → α → Prop} {xs : List α}
    {a b} (p : Path lt col a xs b) :
    col a ≤ col b+xs.length ∧ col b ≤ col a+xs.length := by
  induction p with
  | stop => simp
  | step _ _ _ _ ih => simp only [List.length_cons]; omega

private theorem path_end {col : α → Nat} {lt : α → α → Prop}
    (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    {a b xs} (p : Path lt col a xs b) : a=b ∨ lt a b := by
  induction p with
  | stop => exact Or.inl rfl
  | step h _ _ _ ih =>
    rcases ih with eq | next
    · exact Or.inr (eq ▸ h)
    · exact Or.inr (tr h next)

private theorem path_members {col : α → Nat} {lt : α → α → Prop}
    (irr : ∀ x, ¬lt x x) (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    {a b xs} (p : Path lt col a xs b) :
    xs.Nodup ∧ ∀ x ∈ xs, lt a x ∧ (x=b ∨ lt x b) := by
  induction p with
  | stop => simp
  | @step a u b tail au _ _ rest ih =>
    obtain ⟨distinct,members⟩ := ih
    refine ⟨List.nodup_cons.mpr ⟨fun h => irr u (members u h).1,distinct⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq | h
    · subst x
      exact ⟨au,path_end (lt := lt) (a := u) (b := b) tr rest⟩
    · exact ⟨tr au (members x h).1,(members x h).2⟩

private theorem length_charge [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (inc : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx := inc x (by simp)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have small := ih (ys := ys.erase x) tail (by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (inc y (by simp [hy])))
    have len := List.length_erase_of_mem hx
    have nz : ys.length ≠ 0 := by cases ys <;> simp_all
    simp only [List.length_cons]
    omega

private theorem branch_charge [DecidableEq α] {lt : α → α → Prop} {col : α → Nat}
    (irr : ∀ x, ¬lt x x) (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    {p u v xs} (walk : Path lt col p xs u) (uv : Incomparable lt u v)
    (maximal : ∀ x, lt p x → lt x u → lt x v → False)
    (others : List α) (complete : ∀ x, Incomparable lt x v → x ∈ others) :
    xs.length ≤ others.length := by
  obtain ⟨distinct,member⟩ := path_members irr tr walk
  apply length_charge distinct
  intro x hx
  obtain ⟨px,eq | xu⟩ := member x hx
  · exact complete x (eq ▸ uv)
  · apply complete
    refine ⟨fun eq => uv.2.2 (eq ▸ xu), fun xv => maximal x px xu xv,
      fun vx => uv.2.2 (tr vx xu)⟩

/-- At a maximal common predecessor the two arms of a physical path are
charged to cells incomparable with the other endpoint. -/
theorem fork_distance [DecidableEq α] {lt : α → α → Prop} {col : α → Nat}
    (irr : ∀ x, ¬lt x x) (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    {p u v xs ys} (pu : Path lt col p xs u) (pv : Path lt col p ys v)
    (uv : Incomparable lt u v) (maximal : ∀ x, lt p x → lt x u → lt x v → False)
    (iu iv : List α) (cu : ∀ x, Incomparable lt x u → x ∈ iu)
    (cv : ∀ x, Incomparable lt x v → x ∈ iv) :
    col u ≤ col v + iu.length + iv.length ∧ col v ≤ col u + iu.length + iv.length := by
  have a := branch_charge irr tr pu uv maximal iv cv
  have vu : Incomparable lt v u := ⟨Ne.symm uv.1,uv.2.2,uv.2.1⟩
  have b := branch_charge irr tr pv vu (fun x h v' u' => maximal x h u' v') iu cu
  have c := path_spans pu
  have d := path_spans pv
  omega

end MapFolding.SpatialLocality
