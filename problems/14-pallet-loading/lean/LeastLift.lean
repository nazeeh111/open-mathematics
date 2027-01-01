import LeastThin
import LeastGrids
import KernelRaw

/-! The original five integers. Sorting is a relabelling of the
orientations. Normalization rounds both pallet lengths down by the
tile gcd. A returned list of grids has exactly the old index set. -/
namespace PalletLoading.Least

def raw (A B u v : ℕ) : Instance := ⟨A,B,⟨min u v,max u v⟩⟩

def normalized (A B u v : ℕ) : Instance :=
  let g := u.gcd v
  ⟨A/g,B/g,⟨min (u/g) (v/g),max (u/g) (v/g)⟩⟩

variable {A B u v n F m : ℕ} {I J : Instance} {gs : Fin m → Grid}

theorem normal_eq (A B u v : ℕ) :
    normalized A B u v = primitive (raw A B u v) := by
  unfold normalized primitive raw
  dsimp only
  rcases le_total u v with ord|ord
  · have cmp : u/u.gcd v ≤ v/u.gcd v := Nat.div_le_div_right ord
    rw [min_eq_left ord,max_eq_right ord,min_eq_left cmp,max_eq_right cmp]
  · have cmp : v/u.gcd v ≤ u/u.gcd v := Nat.div_le_div_right ord
    rw [min_eq_right ord,max_eq_left ord,min_eq_right cmp,max_eq_left cmp,Nat.gcd_comm v u]

theorem raw_ok (hu : 0 < u) (hv : 0 < v) : (raw A B u v).Ok :=
  ⟨lt_min hu hv,hu.trans_le (le_max_left _ _)⟩

theorem norm_spec (hu : 0 < u) (hv : 0 < v) :
    (normalized A B u v).Ok ∧ Identical (raw A B u v) (normalized A B u v) := by
  rw [normal_eq]
  obtain ⟨ok,h,-⟩ := primitive_spec (raw_ok (A:=A) (B:=B) hu hv)
  exact ⟨ok,h⟩

theorem normalize (hu : 0 < u) :
    RealPacks A B u v n ↔ (normalized A B u v).Packs n := Waste.normal_iff hu

theorem real_minimum (hu : 0 < u) (hv : 0 < v) (A B : ℕ) :
    let I := normalized A B u v
    let C := least I
    C.Ok ∧ C.sides.x.Coprime C.sides.y ∧
    Identical (raw A B u v) C ∧
    (∀ n, RealPacks A B u v n ↔ C.Packs n) ∧
    ∀ n, (test I n = false → ¬ RealPacks A B u v n) ∧
      (test I n = true → 0 ≤ waste C n ∧
        ∀ J, J.Ok → Identical (raw A B u v) J →
          waste C n ≤ waste J n ∧ waste C n ≤ waste (primitive J) n) := by
  let I := normalized A B u v
  obtain ⟨ok,e⟩ := norm_spec (A:=A) (B:=B) hu hv
  obtain ⟨p,c,eq,iff,_⟩ := minimal ok
  refine ⟨p,c,e.trans eq,fun n => (normalize hu).trans (iff n),fun n => ?_⟩
  obtain ⟨no,yes⟩ := arithmetic ok n
  refine ⟨fun bad fit => no bad ((normalize hu).mp fit),fun good => ?_⟩
  obtain ⟨s,cmp⟩ := yes good
  exact ⟨s, fun J other same => cmp J other (e.swap.trans same)⟩

theorem real_sparse (hu : 0 < u) (hv : 0 < v) (hF : 0 < F) (A B : ℕ) :
    let I := normalized A B u v
    let J := smallRatio I F
    Sparse J F ∧ Identical (raw A B u v) J ∧
      ∀ n, RealPacks A B u v n ↔ J.Packs n := by
  obtain ⟨ok,e⟩ := norm_spec (A:=A) (B:=B) hu hv
  obtain ⟨sp,eq,iff⟩ := chosen_spec ok hF
  exact ⟨sp,e.trans eq,fun n => (normalize hu).trans (iff n)⟩

/-- Only grid origins are evaluated. The tile labels in the output
are in increasing order even if the input lengths were reversed. -/
def restore (A B u v : ℕ) (J : Instance) (gs : Fin m → Grid) :=
  fun i => move J.sides (raw A B u v).sides (gs i)

theorem original_grids (hu : 0 < u) (hv : 0 < v) (ok : J.Ok)
    (eq : Identical (raw A B u v) J) (h : Layout J gs n) :
    Layout (raw A B u v) (restore A B u v J gs) n ∧
    (∀ i, (restore A B u v J gs i).first = (gs i).first ∧
      (restore A B u v J gs i).cols = (gs i).cols ∧
      (restore A B u v J gs i).rows = (gs i).rows) ∧
    RealPacks A B u v n := by
  have lift := transport_grid ok (OneWay.of_same eq.swap) h
  obtain ⟨pos,e⟩ := norm_spec (A:=A) (B:=B) hu hv
  have fits := layout_sound (raw_ok hu hv) lift
  exact ⟨lift,fun _ => ⟨rfl,rfl,rfl⟩,
    (normalize hu).mpr ((e.equivalent (raw_ok hu hv) pos n).mp fits)⟩

theorem lift_sparse (hu : 0 < u) (hv : 0 < v) (hF : 0 < F)
    (h : Layout (smallRatio (normalized A B u v) F) gs n) :
    let J := smallRatio (normalized A B u v) F
    Layout (raw A B u v) (restore A B u v J gs) n ∧ RealPacks A B u v n := by
  obtain ⟨sp,e,-⟩ := real_sparse hu hv hF A B
  obtain ⟨out,-,fit⟩ := original_grids hu hv sp.1 e h
  exact ⟨out,fit⟩

#print axioms real_minimum
#print axioms real_sparse
#print axioms original_grids
#print axioms lift_sparse
end PalletLoading.Least
