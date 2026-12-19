import Samples

/-! The number of active tiles in every starting residue is determined,
modulo the tile width, by the vacancies in the prefix through that column. -/
namespace PalletLoading.Phases
open Lines Finset
variable {n W H m w j x : ℕ} {Z : Fin n → Box}

def holes (S : Finset (ℕ × ℕ)) (x : ℕ) : ℕ :=
  ∑ z ∈ S, if z.1=x then 1 else 0

private theorem single (q : Box) (x : ℕ) :
    holes q.cells x = if x ∈ q.xs then q.h else 0 := by
  unfold holes Box.cells
  rw [sum_product]
  calc
    _ = ∑ i ∈ q.xs, if i=x then q.h else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i=x <;> simp [h,Box.ys]
    _ = _ := by rw [sum_ite_eq']

theorem height (g : Good Z W H m w) (ne : m ≠ w) (hx : x<W) :
    w*count Z x m + m*count Z x w + holes (missing Z W H) x = H := by
  have all : holes (cover Z) x = ∑ i ∈ active Z x, (Z i).h := by
    unfold holes cover
    rw [sum_biUnion (by intro i _ k _ h; exact g.sep i k h)]
    unfold active
    rw [sum_filter]
    exact sum_congr rfl fun i _ => single (Z i) x
  have eq : holes (missing Z W H) x + holes (cover Z) x = holes (board W H).cells x :=
    sum_sdiff g.sub
  rw [all,g.by_width ne,single,if_pos (by simp [board,Box.xs,axis_mem,hx])] at eq
  change _ = H at eq
  omega

def phase (Z : Fin n → Box) (x m j : ℕ) :=
  ∑ i : Fin n, if x ∈ (Z i).xs ∧ (Z i).w=m ∧ (Z i).x%m=j then (1:ℕ) else 0

def atPhase (m j x : ℕ) : ℕ := if x%m=j then 1 else 0

theorem phase_le (Z : Fin n → Box) (x m j : ℕ) : phase Z x m j ≤ count Z x m := by
  unfold phase count
  refine sum_le_sum fun i _ => ?_
  by_cases h : (Z i).x%m=j <;> simp [h]

theorem distinct {k : ℕ} (Z : Fin n → Box) (x m : ℕ) (ne : j≠k) :
    phase Z x m j + phase Z x m k ≤ count Z x m := by
  unfold phase count
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : (Z i).x%m=j
  · simp [h,ne]
  · by_cases z : (Z i).x%m=k <;> simp [h,z,Ne.symm ne]

private theorem start (Z : Fin n → Box) (m j : ℕ) :
    phase Z 0 m j = count Z 0 m * atPhase m j 0 := by
  unfold phase count
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 ∈ (Z i).xs
  · have z : (Z i).x=0 := Nat.eq_zero_of_le_zero (axis_mem.mp h).1
    simp only [h,z,atPhase,true_and]
    split_ifs <;> omega
  · simp [h]

theorem change (Z : Fin n → Box) (x m j : ℕ) :
    phase Z (x+1) m j + count Z x m * atPhase m j (x+1) =
    phase Z x m j + count Z (x+1) m * atPhase m j (x+1) := by
  unfold phase count
  rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (Z i).w=m
  · simp only [h,true_and,and_true,Box.xs,axis_mem]
    by_cases z : (Z i).x=x+1
    · simp only [z,atPhase]
      split_ifs <;> omega
    by_cases e : (Z i).x+m=x+1
    · have q : (Z i).x%m=(x+1)%m := by rw [← e,Nat.add_mod_right]
      simp only [q,atPhase]
      split_ifs <;> omega
    have st : ((Z i).x≤x+1 ∧ x+1<(Z i).x+m) ↔ ((Z i).x≤x ∧ x<(Z i).x+m) := by
      omega
    simp only [st]
  · simp [h]

theorem stable (Z : Fin n → Box) (h : (x+1)%m ≠ j) :
    phase Z (x+1) m j = phase Z x m j := by
  simpa [atPhase,h] using change Z x m j

theorem goes (Z : Fin n → Box) (x m : ℕ) :
    phase Z (x+1) m ((x+1)%m) + count Z x m =
    phase Z x m ((x+1)%m) + count Z (x+1) m := by
  simpa [atPhase] using change Z x m ((x+1)%m)

def enters (S : Finset (ℕ × ℕ)) (x m j : ℕ) :=
  ∑ z ∈ S, if z.1≤x then atPhase m j z.1 else 0

def exits (S : Finset (ℕ × ℕ)) (x m j : ℕ) :=
  ∑ z ∈ S, if z.1<x then atPhase m j (z.1+1) else 0

private theorem more (S : Finset (ℕ × ℕ)) (x m j : ℕ) :
    enters S (x+1) m j = enters S x m j + holes S (x+1)*atPhase m j (x+1) ∧
    exits S (x+1) m j = exits S x m j + holes S x*atPhase m j (x+1) := by
  unfold enters exits holes
  constructor <;> rw [sum_mul,← sum_add_distrib] <;> refine sum_congr rfl fun z _ => ?_
  · by_cases h : z.1=x+1
    · simp [h]
    · have h' : z.1≤x+1 ↔ z.1≤x := by omega
      simp [h,h']
  · by_cases h : z.1=x
    · simp [h]
    · have h' : z.1<x+1 ↔ z.1<x := by omega
      simp only [h,h',if_false,zero_mul,add_zero]

theorem at_column (g : Good Z W H m w) (ne : m ≠ w) (hx : x<W) :
    w*count Z x m + holes (missing Z W H) x ≡ H [MOD m] := by
  conv => rhs; rw [← height g ne hx]
  rw [add_right_comm (w*count Z x m) (m*_)]
  simpa only [add_zero] using (Nat.ModEq.refl (w*count Z x m + holes (missing Z W H) x)).add
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m (count Z x w))).symm

/-- A prefix formula applicable to any set of missing cells. -/
theorem prefix_law (g : Good Z W H m w) (ne : m ≠ w) (hx : x<W) (j : ℕ) :
    w*phase Z x m j + enters (missing Z W H) x m j ≡
      H*atPhase m j 0 + exits (missing Z W H) x m j [MOD m] := by
  let S := missing Z W H
  induction x with
  | zero =>
    have et : enters S 0 m j = holes S 0 * atPhase m j 0 := by
      unfold enters holes
      rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : z.1=0 <;> simp [h]
    have ex : exits S 0 m j = 0 := by simp [exits]
    rw [start,et,ex,add_zero,← mul_assoc,← add_mul]
    exact (at_column g ne hx).mul_right _
  | succ x ih =>
    have old := ih (by omega)
    obtain ⟨et,ex⟩ := more S x m j
    let r := atPhase m j (x+1)
    have adj := ((at_column g ne hx).trans (at_column g ne (x:=x) (by omega)).symm).mul_right r
    rw [et,ex]
    apply Nat.ModEq.add_right_cancel' (w*count Z x m*r)
    calc
      _ = (w*phase Z x m j + enters S x m j) +
             (w*count Z (x+1) m + holes S (x+1))*r := by
            have mv := congrArg (w*·) (change Z x m j)
            dsimp only [r,S]
            dsimp only at mv
            rw [mul_add,mul_add w,← mul_assoc w (count Z x m),
                ← mul_assoc w (count Z (x+1) m)] at mv
            rw [add_mul]
            omega
      _ ≡ H*atPhase m j 0 + exits S x m j +
             (w*count Z x m + holes S x)*r [MOD m] := old.add adj
      _ = _ := by rw [add_mul]; dsimp only [S,r]; omega

#print axioms prefix_law
#print axioms height
end PalletLoading.Phases
