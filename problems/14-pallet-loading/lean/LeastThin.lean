import LeastInflate

/-! An efficient choice of the scalar once the supporting walls are known.
The result also gives explicit upper bounds on every new dimension. -/
namespace PalletLoading.Least

variable {u c p : Dir} {I : Instance} {S T s F : ℕ}

def amount (I : Instance) (F : ℕ) :=
  let C := least I
  let L := tight I (parents I).1
  1+F*(max C.W C.H + max L.W L.H)

def chosen (I : Instance) (F : ℕ) :=
  blend (canonical I) (parents I).1 (amount I F) 1

def smallRatio (I : Instance) (F : ℕ) :=
  let C := least I
  let L := tight I (parents I).1
  let s := amount I F
  (⟨s*C.W+L.W,s*C.H+L.H,chosen I F⟩ : Instance)

theorem shrink_one (ok : Positive u) (pos : Positive c) (e : Same u c S T)
    (det : Neighbors p c) (hF : 0 < F)
    (large : F * (wall u c S + wall u p S) < s) :
    let v := blend c p s 1
    Same u v S (s*wall u c S + wall u p S) ∧
    F * (s*wall u c S + wall u p S) < v.x*v.y ∧
    Unique v (s*wall u c S + wall u p S) := by
  let v := blend c p s 1
  have sp : 0 < s := lt_of_le_of_lt (Nat.zero_le _) large
  have margin : wall u p S < s :=
    lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hF)) large
  have maxEq : wall u v S = s*wall u c S + wall u p S := by
    rw [show v = blend c p s 1 from rfl, linear_wall ok pos e (Or.inl det),one_mul]
  have okay := fits_large ok pos e det margin
  have small : F*(s*wall u c S + wall u p S) < v.x*v.y := by
    calc
      _ ≤ F*(s*wall u c S + s*wall u p S) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ sp) _)
      _ = s * (F * (wall u c S + wall u p S)) := by ring
      _ < s*s := Nat.mul_lt_mul_of_pos_left large sp
      _ ≤ v.x*v.y := Nat.mul_le_mul
        ((Nat.le_mul_of_pos_right s pos.1).trans (Nat.le_add_right _ _))
        ((Nat.le_mul_of_pos_right s pos.2).trans (Nat.le_add_right _ _))
  obtain ⟨i,j,-,hit⟩ := attain u v S
  have cp : v.x.Coprime v.y := (neighbor_large det s).primitive_left
  refine ⟨?_,small,i,j,hit.trans maxEq,fun _ _ e' =>
    unique_price cp ((Nat.le_mul_of_pos_left _ hF).trans_lt small) (hit.trans maxEq) e'⟩
  rw [← maxEq]
  exact okay

theorem chosen_spec (ok : I.Ok) (hF : 0 < F) :
    Sparse (smallRatio I F) F ∧ Identical I (smallRatio I F) ∧
    ∀ n, I.Packs n ↔ (smallRatio I F).Packs n := by
  let C := least I
  let L := tight I (parents I).1
  let p := (parents I).1
  let s := amount I F
  have f := parent_spec ok
  have pos : Positive C.sides := f.center.1
  have eq : Identical I C := compact ok f.center
  have det : Neighbors p C.sides := f.neighbors.mediant_left
  have sp : 0 < s := Nat.add_pos_left (by decide) _
  have upper : F*(max C.W C.H + max L.W L.H) < s := by
    unfold s amount C L
    dsimp only
    omega
  have first : F*(C.W+L.W) < s := lt_of_le_of_lt (Nat.mul_le_mul_left F
    (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))) upper
  have second : F*(C.H+L.H) < s := lt_of_le_of_lt (Nat.mul_le_mul_left F
    (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))) upper
  obtain ⟨w,m,x⟩ := shrink_one ok pos eq.1 det hF first
  obtain ⟨h,n,y⟩ := shrink_one ok pos eq.2 det hF second
  have e : Identical I (smallRatio I F) := ⟨w,h⟩
  have hp : (smallRatio I F).Ok :=
    ⟨(Nat.mul_pos sp pos.1).trans_le (Nat.le_add_right _ _),
      (Nat.mul_pos sp pos.2).trans_le (Nat.le_add_right _ _)⟩
  exact ⟨⟨hp,(neighbor_large det s).primitive_left,m,n,x,y⟩,e,e.equivalent ok hp⟩

def Below (I J : Instance) :=
  I.W ≤ J.W ∧ I.H ≤ J.H ∧ I.sides.x ≤ J.sides.x ∧ I.sides.y ≤ J.sides.y

theorem center_limits (ok : I.Ok) :
    Below (least I) I ∧ Below (tight I (parents I).1) I := by
  have bound (z : Dir) (p : z.x ≤ I.sides.x ∧ z.y ≤ I.sides.y) :
      Below (tight I z) I := ⟨smaller p _,smaller p _,p⟩
  have main := (parent_spec ok).least (self ok)
  refine ⟨bound _ main,bound _ ⟨?_,?_⟩⟩
  · exact (Nat.le_add_right _ _).trans main.1
  · exact (Nat.le_add_right _ _).trans main.2

theorem amount_limit (ok : I.Ok) (F : ℕ) :
    amount I F ≤ 1+F*(2*max I.W I.H) := by
  obtain ⟨⟨x,y,-⟩,⟨u,v,-⟩⟩ := center_limits ok
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [two_mul]
  exact Nat.add_le_add (max_le_max x y) (max_le_max u v)

theorem dimension_limits (ok : I.Ok) (F : ℕ) :
    let J := smallRatio I F
    let d := 2+F*(2*max I.W I.H)
    J.W ≤ d*I.W ∧ J.H ≤ d*I.H ∧
    J.sides.x ≤ d*I.sides.x ∧ J.sides.y ≤ d*I.sides.y := by
  have bound {a b w : ℕ} (ha : a ≤ w) (hb : b ≤ w) :
      amount I F * a + b ≤ (2+F*(2*max I.W I.H))*w := by
    have s := amount_limit ok F
    calc
      _ ≤ (1+F*(2*max I.W I.H))*w+w := Nat.add_le_add (Nat.mul_le_mul s ha) hb
      _ = _ := by ring
  obtain ⟨⟨w,h,x,y⟩,⟨u,v,z,t⟩⟩ := center_limits ok
  have q := bound x z
  have r := bound y t
  refine ⟨bound w u,bound h v,?_,?_⟩
  · simp only [smallRatio,chosen,blend,one_mul]
    exact q
  · simp only [smallRatio,chosen,blend,one_mul]
    exact r

#print axioms chosen_spec
#print axioms dimension_limits
end PalletLoading.Least
