import LeastWaste
import PhaseWords

/-! An exact profile representative whose walls have unique fillings
and are arbitrarily small compared with one tile area. A dyadic choice
of the scale controls the size of all output fields. -/
namespace PalletLoading.Least
open AxisChange

variable {u c p l r : Dir} {S T s k i j i' j' F : ℕ} {I : Instance}

theorem neighbor_large (det : Neighbors p c) (s : ℕ) :
    Neighbors (blend c p s 1) c := by
  unfold Neighbors blend
  dsimp only
  calc
    _ = s*c.x*c.y + p.x*c.y := by ring
    _ = _ := by rw [show p.x*c.y = p.y*c.x+1 from det]; ring

theorem fits_large (ok : Positive u) (pos : Positive c) (e : Same u c S T)
    (det : Neighbors p c) (margin : wall u p S < s) :
    Same u (blend c p s 1) S (wall u (blend c p s 1) S) := by
  intro i j
  constructor
  · exact support ok _
  · intro fit
    by_contra bad
    have price : wall u c S < value c i j :=
      lt_of_not_ge (mt ((e.tighten ok) i j).mpr bad)
    have more := Nat.mul_le_mul_left s (show wall u c S+1 ≤ value c i j from price)
    rw [Nat.mul_succ] at more
    rw [value_blend,linear_wall ok pos e (Or.inl det),one_mul,one_mul] at fit
    omega

theorem smaller (small : p.x ≤ u.x ∧ p.y ≤ u.y) (S : ℕ) :
    wall u p S ≤ S := by
  apply upper
  intro i j hi
  exact (Nat.add_le_add (Nat.mul_le_mul_left i small.1)
    (Nat.mul_le_mul_left j small.2)).trans hi

def Unique (u : Dir) (S : ℕ) : Prop :=
  ∃ i j, value u i j = S ∧ ∀ i' j', value u i' j' = S → i' = i ∧ j' = j

theorem unique_price (cop : u.x.Coprime u.y)
    (lt : S < u.x*u.y) (e : value u i j = S) (e' : value u i' j' = S) :
    i' = i ∧ j' = j := by
  have hi : i < u.y := by
    apply Nat.lt_of_mul_lt_mul_left
    exact lt_of_le_of_lt (show u.x*i ≤ S by rw [← e]; unfold value; rw [Nat.mul_comm]; omega) lt
  have hi' : i' < u.y := by
    apply Nat.lt_of_mul_lt_mul_left
    exact lt_of_le_of_lt (show u.x*i' ≤ S by rw [← e']; unfold value; rw [Nat.mul_comm]; omega) lt
  have hy : j < u.x := by
    apply Nat.lt_of_mul_lt_mul_right
    exact lt_of_le_of_lt (show j*u.y ≤ S by rw [← e]; unfold value; omega) lt
  have hy' : j' < u.x := by
    apply Nat.lt_of_mul_lt_mul_right
    exact lt_of_le_of_lt (show j'*u.y ≤ S by rw [← e']; unfold value; omega) lt
  have eq : u.x*i + u.y*j = u.x*i'+u.y*j' := by
    rw [Nat.mul_comm u.x,Nat.mul_comm u.y,Nat.mul_comm u.x,Nat.mul_comm u.y]
    exact e.trans e'.symm
  have a := PalletLoading.countsCongruentOfSameHeight cop.symm eq
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hi'] at a
  have b := PalletLoading.countsCongruentOfSameHeight (i:=j) (j:=j') (u:=i) (v:=i')
    cop (by omega)
  rw [Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hy'] at b
  exact ⟨a.symm,b.symm⟩

theorem thin (ok : Positive u) (pos : Positive c) (e : Same u c S T)
    (det : Neighbors p c) (dominates : c.x ≤ u.x ∧ c.y ≤ u.y)
    (below : p.x ≤ c.x ∧ p.y ≤ c.y)
    (scale : 2*F*S < s) :
    F * wall u (blend c p s 1) S < (blend c p s 1).x * (blend c p s 1).y := by
  have ca := smaller dominates S
  have pa := smaller (show p.x ≤ u.x ∧ p.y ≤ u.y from
    ⟨below.1.trans dominates.1,below.2.trans dominates.2⟩) S
  have positive : 1 ≤ s := by omega
  have small : wall u (blend c p s 1) S ≤ s * S + s * S := by
    rw [linear_wall ok pos e (Or.inl det),one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ca) (pa.trans (Nat.le_mul_of_pos_left S positive))
  calc
    _ ≤ F * (s*S+s*S) := Nat.mul_le_mul_left F small
    _ = s * (2*F*S) := by ring
    _ < s*s := Nat.mul_lt_mul_of_pos_left scale positive
    _ ≤ _ := Nat.mul_le_mul ((Nat.le_mul_of_pos_right s pos.1).trans (Nat.le_add_right _ _))
      ((Nat.le_mul_of_pos_right s pos.2).trans (Nat.le_add_right _ _))

def power (I : Instance) (F : ℕ) := 2^(Nat.log2 (2*F*(I.W+I.H+1))+1)

def blow (I : Instance) (F : ℕ) :=
  blend (canonical I) (parents I).1 (power I F) 1

def reduced (I : Instance) (F : ℕ) := tight I (blow I F)

theorem power_size (I : Instance) (hF : 0 < F) :
    2*F*(I.W+I.H+1) < power I F ∧ power I F ≤ 4*F*(I.W+I.H+1) := by
  let v := 2*F*(I.W+I.H+1)
  have pv : 0 < v := Nat.mul_pos (Nat.mul_pos (by decide) hF) (Nat.succ_pos _)
  have lower : 2^v.log2 ≤ v := by
    by_contra! bad
    have := (Nat.log2_lt pv.ne').mpr bad
    omega
  refine ⟨(Nat.log2_lt pv.ne').mp (Nat.lt_succ_self _),?_⟩
  calc
    power I F = 2^v.log2 * 2 := pow_succ _ _
    _ ≤ v*2 := Nat.mul_le_mul_right _ lower
    _ = _ := by unfold v; ring

theorem scale_limits (I : Instance) (hF : 0 < F) :
    2*F*I.W < power I F ∧ 2*F*I.H < power I F := by
  obtain ⟨lo,-⟩ := power_size I hF
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) lo,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) lo⟩

structure Sparse (J : Instance) (F : ℕ) : Prop where
  valid : J.Ok
  primitive : J.sides.x.Coprime J.sides.y
  width : F*J.W < J.sides.x*J.sides.y
  height : F*J.H < J.sides.x*J.sides.y
  rows : Unique J.sides J.W
  columns : Unique J.sides J.H

private theorem smaller_parent (ok : I.Ok) :
    let p := (parents I).1
    let c := canonical I
    (c.x ≤ I.sides.x ∧ c.y ≤ I.sides.y) ∧
    (p.x ≤ c.x ∧ p.y ≤ c.y) ∧ p.x ≤ I.sides.x ∧ p.y ≤ I.sides.y := by
  have h := (parent_spec ok).least (self ok)
  have k : (parents I).1.x ≤ (canonical I).x ∧ (parents I).1.y ≤ (canonical I).y :=
    ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  exact ⟨h,k,k.1.trans h.1,k.2.trans h.2⟩

theorem reduced_spec (ok : I.Ok) (hF : 0 < F) :
    Sparse (reduced I F) F ∧ Identical I (reduced I F) ∧
    ∀ n, I.Packs n ↔ (reduced I F).Packs n := by
  let c := canonical I
  let p := (parents I).1
  let d := power I F
  let z := blow I F
  have f := parent_spec ok
  have e : Identical I (tight I c) := compact ok f.center
  have pos : Positive c := f.center.1
  have det : Neighbors p c := f.neighbors.mediant_left
  obtain ⟨mc,pc,mp⟩ := smaller_parent ok
  obtain ⟨lw,lh⟩ := scale_limits I hF
  have scaled : 0 < d := lt_of_le_of_lt (Nat.zero_le _) lw
  have zp : Positive z :=
    ⟨(Nat.mul_pos scaled pos.1).trans_le (Nat.le_add_right _ _),
      (Nat.mul_pos scaled pos.2).trans_le (Nat.le_add_right _ _)⟩
  have cp : z.x.Coprime z.y := (neighbor_large det d).primitive_left
  have fw : I.W ≤ 2*F*I.W := Nat.le_mul_of_pos_left _ (by omega)
  have fh : I.H ≤ 2*F*I.H := Nat.le_mul_of_pos_left _ (by omega)
  have ew := fits_large ok pos e.1 det ((smaller mp _).trans_lt (fw.trans_lt lw))
  have eh := fits_large ok pos e.2 det ((smaller mp _).trans_lt (fh.trans_lt lh))
  have wx : F*wall I.sides z I.W < z.x*z.y := thin ok pos e.1 det mc pc lw
  have hy : F*wall I.sides z I.H < z.x*z.y := thin ok pos e.2 det mc pc lh
  have unique (S : ℕ) (lt : F*wall I.sides z S < z.x*z.y) : Unique z (wall I.sides z S) := by
    obtain ⟨i,j,-,yes⟩ := attain I.sides z S
    exact ⟨i,j,yes,fun _ _ e' => unique_price cp
      ((Nat.le_mul_of_pos_left _ hF).trans_lt lt) yes e'⟩
  have exactWalls : Identical I (reduced I F) := ⟨ew,eh⟩
  exact ⟨⟨zp,cp,wx,hy,unique I.W wx,unique I.H hy⟩,exactWalls,
    fun n => exactWalls.equivalent ok zp n⟩

end PalletLoading.Least
