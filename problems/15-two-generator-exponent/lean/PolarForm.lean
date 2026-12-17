import QuotientCriterion
import PlaneReduction

/-!
The symmetric commutator form can be specified by translation differences.
It is unnecessary to count pairs separately in each of the ten planes.
An arbitrary collection of bits indexed by a nonzero translation, a linear
part, and an edge type works. The diagonal on paired vectors is linear.
-/
namespace AffineVoltage
open AffineRank PlaneReduction

abbrev J := Q × Fin 3
abbrev Coeff := Matrix → Matrix → Fin 3 → ZMod 2
abbrev Scalar := Q → Fin 3 → ZMod 4
abbrev Form := Bits J →+ Bits J →+ ZMod 2

noncomputable section

open Classical
local instance : Fintype J := Fintype.ofFinite J

/-- The diagonal is zero independently of the supplied coefficient at zero. -/
def pol (b : Coeff) (e f : J) : ZMod 2 :=
  if tr e.1 ≠ tr f.1 ∧ sl e.1 = sl f.1 ∧ e.2 = f.2 then
    b (tr e.1 ^^^ tr f.1) (sl e.1) e.2 else 0

theorem pol_comm (b : Coeff) (e f : J) : pol b e f = pol b f e := by
  unfold pol
  split
  · rename_i h
    rw [if_pos ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩,BitVec.xor_comm,h.2.1,h.2.2]
  · rename_i h
    exact (if_neg (fun hx => h ⟨hx.1.symm,hx.2.1.symm,hx.2.2.symm⟩)).symm

def idx (e : J) : Fin (Fintype.card J) := Fintype.equivFin J e
def oriented (b : Coeff) (e f : J) : ZMod 2 :=
  if idx e < idx f then pol b e f else 0

theorem oriented_pair (b : Coeff) (e f : J) :
    oriented b e f + oriented b f e = pol b e f := by
  unfold oriented
  rcases lt_trichotomy (idx e) (idx f) with h | h | h
  · simp [h,not_lt_of_ge h.le]
  · have he : e = f := (Fintype.equivFin J).injective h
    subst f
    simp [pol]
  · simp [h,not_lt_of_ge h.le,pol_comm b f e]

def form (b : Coeff) : Form where
  toFun x := {
    toFun := fun y => ∑ e : J, ∑ f : J, x e * (y f * oriented b e f)
    map_zero' := by simp
    map_add' := by
      intro y z
      simp only [Pi.add_apply,add_mul,mul_add, Finset.sum_add_distrib] }
  map_zero' := by ext; simp
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.add_apply,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,
      add_mul,Finset.sum_add_distrib]

def unit (e : J) : Bits J := fun f => if e = f then 1 else 0

theorem form_basis (b : Coeff) (e f : J) : form b (unit e) (unit f) = oriented b e f := by
  change (∑ i : J, ∑ j : J, unit e i * (unit f j * oriented b i j)) = _
  simp [unit,ite_mul]

def move (q : Q) (e : J) : J := (q * e.1,e.2)
@[simp] theorem move_tr (q : Q) (e : J) : tr (move q e).1 = tr q ^^^ mm (sl q) (tr e.1) := rfl
@[simp] theorem move_sl (q : Q) (e : J) : sl (move q e).1 = mm (sl q) (sl e.1) := rfl
@[simp] theorem move_tag (q : Q) (e : J) : (move q e).2 = e.2 := rfl

def paired (t : Q) (e : J) := unit e + unit (move t e)
def diag (b : Coeff) (t : Q) (e : J) : ZMod 2 :=
  if tr t = 0 then 0 else b (tr t) (sl e.1) e.2

private theorem xor_shift (t x y : Matrix) : (t ^^^ x) ^^^ (t ^^^ y) = x ^^^ y := by
  calc
    _ = (t ^^^ t) ^^^ (x ^^^ y) := by ac_rfl
    _ = _ := by simp

theorem pol_move (b : Coeff) (t : Q) (ht : sl t = oneMat) (e f : J) :
    pol b (move t e) (move t f) = pol b e f := by
  simp only [pol, move_tr, move_sl, move_tag, ht, one_mm, ne_eq, BitVec.xor_right_inj, xor_shift]

theorem pol_cross (b : Coeff) (t : Q) (ht : sl t = oneMat) (e f : J) :
    pol b (move t e) f = pol b e (move t f) := by
  have h : move t (move t f) = f := by
    have tt : t*t = 1 := by simpa only [pow_two] using sl_one_square t ht
    simp [move,← mul_assoc,tt]
  simpa only [h] using pol_move b t ht e (move t f)

theorem pol_diag (b : Coeff) (t : Q) (ht : sl t = oneMat) (e : J) :
    pol b e (move t e) = diag b t e := by
  have eq : tr e.1 ^^^ (tr t ^^^ tr e.1) = tr t := by
    rw [BitVec.xor_comm,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  have iff : tr e.1 = tr t ^^^ tr e.1 ↔ tr t = 0 :=
    (BitVec.xor_eq_zero_iff.symm).trans (by rw [eq]; rfl)
  simp [pol,ht,one_mm,diag,eq,iff]

theorem diag_pair (b : Coeff) (t : Q) (ht : sl t = oneMat) (e : J) :
    form b (paired t e) (paired t e) = diag b t e := by
  simp only [paired, map_add, AddMonoidHom.add_apply, form_basis]
  have zero (i : J) : oriented b i i = 0 := by simp [oriented]
  rw [zero,zero,zero_add,add_zero,oriented_pair,pol_comm b (move t e) e,pol_diag b t ht]

theorem isotropic (b : Coeff) (t : Q) (ht : sl t = oneMat) (e f : J) :
    form b (paired t e) (paired t f) + form b (paired t f) (paired t e) = 0 := by
  calc
    _ = (pol b e f + pol b (move t e) (move t f)) +
        (pol b (move t e) f + pol b e (move t f)) := by
      simp only [paired, map_add, AddMonoidHom.add_apply, form_basis, ← oriented_pair]
      ac_rfl
    _ = 0 := by
      have canc : ∀ z : ZMod 2, z+z=0 := by decide
      rw [pol_move b t ht,pol_cross b t ht,canc,canc,add_zero]

theorem paired_sum (b : Coeff) (t : Q) (ht : sl t = oneMat) (xs : List J) :
    form b (xs.map (paired t)).sum (xs.map (paired t)).sum = (xs.map (diag b t)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have cross : form b (paired t x) (xs.map (paired t)).sum +
        form b (xs.map (paired t)).sum (paired t x) = 0 := by
      clear ih
      induction xs with
      | nil => simp
      | cons y ys h =>
        rw [List.map_cons,List.sum_cons,map_add,map_add,AddMonoidHom.add_apply]
        rw [add_add_add_comm, isotropic b t ht, h, add_zero]
    simp only [List.map_cons,List.sum_cons,map_add,AddMonoidHom.add_apply,diag_pair b t ht,ih]
    calc
      _ = diag b t x + (xs.map (diag b t)).sum +
          (form b (paired t x) (xs.map (paired t)).sum +
          form b (xs.map (paired t)).sum (paired t x)) := by ac_rfl
      _ = _ := by rw [cross,add_zero]
end
end AffineVoltage
