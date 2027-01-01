import LeastParents

/-! The first acceptable mediant. Rather than assume the existence of
a suitable pair of parents, we prove it by following the source through
the positive cones. The numerical reference search uses one mediant
at a time. No complexity bound on an accelerated search is asserted. -/
namespace PalletLoading.Least

variable {u v z l r : Dir} {I : Instance} {S x y i j n : ℕ}

def sample (u z : Dir) (S : ℕ) :=
  let m := wall u z S
  let stop := max S m + 1
  (List.range stop).all (fun i => (List.range stop).all
    (fun j => decide (value u i j ≤ S ↔ value z i j ≤ m)))

theorem sample_iff (ok : Positive u) (pos : Positive z) (S : ℕ) :
    sample u z S = true ↔ Same u z S (wall u z S) := by
  simp only [sample,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro test i j
    by_cases lo : i < max S (wall u z S)+1 ∧ j < max S (wall u z S)+1
    · exact test i lo.1 j lo.2
    have iu := Nat.le_mul_of_pos_right i ok.1
    have ju := Nat.le_mul_of_pos_right j ok.2
    have iz := Nat.le_mul_of_pos_right i pos.1
    have jz := Nat.le_mul_of_pos_right j pos.2
    unfold value
    omega
  · exact fun e i _ j _ => e i j

def fits (I : Instance) (z : Dir) : Bool :=
  decide (0 < z.x ∧ 0 < z.y) && sample I.sides z I.W && sample I.sides z I.H

theorem fits_iff (ok : I.Ok) (z : Dir) :
    fits I z = true ↔ Permitted I z := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,a⟩,b⟩
    exact ⟨p,_,_,(sample_iff ok p I.W).mp a,(sample_iff ok p I.H).mp b⟩
  · intro good
    have e := compact ok good
    exact ⟨⟨good.1,(sample_iff ok good.1 I.W).mpr e.1⟩,
      (sample_iff ok good.1 I.H).mpr e.2⟩

/-- All admissible integral directions have strictly positive integral
coordinates in the given basis. -/
def Encloses (I : Instance) (l r : Dir) : Prop :=
  ∀ z, Permitted I z → ∃ x y, 0 < x ∧ 0 < y ∧ z = blend l r x y

structure Frame (I : Instance) (l r : Dir) : Prop where
  neighbors : Neighbors l r
  contains : Encloses I l r
  center : Permitted I (mid l r)

private theorem central {a : ℕ} (good : Permitted I (blend l r a a)) :
    Permitted I (mid l r) := by
  apply Permitted.divide (s:=a)
  have e : multiple (mid l r) a = blend l r a a := by
    simp [multiple,mid,blend,Nat.mul_add]
  rw [e]
  exact good

/-- Permitted directions cannot straddle a forbidden mediant. This
uses closure of reversible profiles under positive combinations. -/
private theorem straddle (left : Permitted I (blend l r x y))
    (right : Permitted I (blend l r i j))
    (less : y < x) (more : i < j) : Permitted I (mid l r) := by
  obtain ⟨a,hx⟩ := Nat.exists_eq_add_of_le less.le
  obtain ⟨b,hj⟩ := Nat.exists_eq_add_of_le more.le
  have comb := left.combine right (show 0 < b by omega) (show 0 < a by omega)
  have id : blend (blend l r x y) (blend l r i j) b a =
      multiple (mid l r) (b*y + a*i + a*b) := by
    simp only [blend,mid,multiple,hx,hj,Dir.mk.injEq]
    constructor <;> ring
  rw [id] at comb
  exact comb.divide

theorem side (left : Permitted I (blend l r x y))
    (right : Permitted I (blend l r i j))
    (outside : ¬Permitted I (mid l r)) :
    (y < x ∧ j < i) ∨ (x < y ∧ i < j) := by
  have xy : x ≠ y := by
    intro e
    rw [e] at left
    exact outside (central left)
  have ij : i ≠ j := by
    intro e
    rw [e] at right
    exact outside (central right)
  rcases lt_or_gt_of_ne xy with e|e
  · exact Or.inr ⟨e,lt_of_le_of_ne (by
      by_contra! wrong
      exact outside (straddle right left wrong e)) ij⟩
  · exact Or.inl ⟨e,lt_of_le_of_ne (by
      by_contra! wrong
      exact outside (straddle left right e wrong)) ij.symm⟩

theorem left_step (l r : Dir) (le : y ≤ x) :
    blend l r x y = blend l (mid l r) (x-y) y := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le le
  rw [h,Nat.add_sub_cancel_left]
  simp only [blend,mid,Dir.mk.injEq]
  constructor <;> ring

theorem right_step (l r : Dir) (le : x ≤ y) :
    blend l r x y = blend (mid l r) r x (y-x) := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le le
  rw [h,Nat.add_sub_cancel_left]
  simp only [blend,mid,Dir.mk.injEq]
  constructor <;> ring

def seek (I : Instance) : ℕ → Dir → Dir → ℕ → ℕ → Dir × Dir
  | 0,l,r,_,_ => (l,r)
  | k+1,l,r,x,y =>
    if fits I (mid l r) then (l,r)
    else if y < x then seek I k l (mid l r) (x-y) y
    else seek I k (mid l r) r x (y-x)

theorem seek_spec (ok : I.Ok) (det : Neighbors l r) (cone : Encloses I l r)
    (xp : 0 < x) (yp : 0 < y) (source : I.sides = blend l r x y)
    (budget : x+y ≤ n) :
    Frame I (seek I n l r x y).1 (seek I n l r x y).2 := by
  induction n generalizing l r x y with
  | zero => omega
  | succ m ih =>
    rw [seek]
    split
    next hit => exact ⟨det,cone,(fits_iff ok _).mp hit⟩
    next empty =>
      have invalid := mt (fits_iff ok _).mpr empty
      have good : Permitted I (blend l r x y) := source ▸ self ok
      split
      next lt =>
        apply ih det.mediant_left _ (show 0 < x-y by omega) yp
          (source.trans (left_step l r lt.le)) (by omega)
        intro z pos
        obtain ⟨i,j,_,positive,eq⟩ := cone z pos
        have other : Permitted I (blend l r i j) := eq ▸ pos
        have cmp := side good other invalid
        exact ⟨i-j,j,by omega,positive,eq.trans (left_step _ _ (by omega))⟩
      next ge =>
        have cmp := side good good invalid
        apply ih det.mediant_right _ xp (show 0 < y-x by omega)
          (source.trans (right_step l r (by omega))) (by omega)
        intro z pos
        obtain ⟨i,j,positive,_,eq⟩ := cone z pos
        have other : Permitted I (blend l r i j) := eq ▸ pos
        have cmp' := side good other invalid
        exact ⟨i,j-i,positive,by omega,eq.trans (right_step _ _ (by omega))⟩

def parents (I : Instance) :=
  seek I (I.sides.x+I.sides.y) ⟨1,0⟩ ⟨0,1⟩ I.sides.x I.sides.y

def canonical (I : Instance) := mid (parents I).1 (parents I).2

theorem parent_spec (ok : I.Ok) : Frame I (parents I).1 (parents I).2 := by
  have start (z : Dir) : z = blend ⟨1,0⟩ ⟨0,1⟩ z.x z.y := by simp [blend]
  exact seek_spec ok (show Neighbors ⟨1,0⟩ ⟨0,1⟩ from rfl)
    (fun z good => ⟨z.x,z.y,good.1.1,good.1.2,start z⟩)
    ok.1 ok.2 (start I.sides) le_rfl

theorem Frame.decompose (f : Frame I l r) (h : Permitted I z) :
    ∃ p s t, (p = l ∨ p = r) ∧ 0 < s ∧ z = blend (mid l r) p s t := by
  obtain ⟨i,j,pi,pj,eq⟩ := f.contains _ h
  rcases le_total i j with le|le
  · exact ⟨r,i,j-i,Or.inr rfl,pi,eq.trans (right_step _ _ le)⟩
  · refine ⟨l,j,i-j,Or.inl rfl,pj,eq.trans ((left_step _ _ le).trans ?_)⟩
    simp [blend,add_comm]

theorem Frame.least (f : Frame I l r) (h : Permitted I z) :
    (mid l r).x ≤ z.x ∧ (mid l r).y ≤ z.y := by
  obtain ⟨p,s,t,_,hs,eq⟩ := f.decompose h
  rw [eq]
  exact ⟨(Nat.le_mul_of_pos_left _ hs).trans (Nat.le_add_right _ _),
    (Nat.le_mul_of_pos_left _ hs).trans (Nat.le_add_right _ _)⟩

theorem Frame.unique {l' r' : Dir} (f : Frame I l r) (g : Frame I l' r') :
    mid l r = mid l' r' := by
  have v := f.least g.center
  have w := g.least f.center
  simp only [mid,Dir.mk.injEq] at *
  omega

end PalletLoading.Least
