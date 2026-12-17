import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A degree-two congruence over F_5. We use integer rows, twisted
periodicity, and explicit integer remainders. -/
namespace SmallPeriods
open Finset
set_option maxHeartbeats 9000000
set_option Elab.async false

def distance (x y : ℤ) : ℤ :=
  if x%5=0 ∧ y%5=0 then 0 else
  if (x%5=2 ∧ y%5=1) ∨ (x%5=3 ∧ y%5=4) then 2 else 4

def slack (x y : ℤ) : ℤ :=
  if y%5=0 then
    if x%5=0 then 0 else if x%5=1 ∨ x%5=4 then 1 else 2
  else if y%5=2 ∨ y%5=3 then 1 else 0

def good (D E P Q w : ℤ) : Prop :=
  E ≤ D+w ∧ (E=0 → (D=0 ∧ w=0) ∨ 6 ≤ D+w) ∧
    (D≠0 → E≠0 → 1+P ≤ w+Q)

instance (D E P Q w : ℤ) : Decidable (good D E P Q w) := by
  unfold good
  infer_instance

lemma local_table : ∀ u v r : Fin 5,
    let a : ℤ := (u.val:ℤ)-2
    let b : ℤ := (v.val:ℤ)-2
    let y : ℤ := r.val
    let x := -(a+b)
    let z := y+b-2*a
    let t := 2*(b-a)
    good (distance x y) (distance z t) (slack x y) (slack z t) (a^2+b^2) := by
  decide +kernel

lemma step {x y a b : ℤ} (hx : (x+a+b)%5=0) (le : a^2+b^2 ≤ 5) :
    good (distance x y) (distance (y+b-2*a) (2*(b-a)))
      (slack x y) (slack (y+b-2*a) (2*(b-a))) (a^2+b^2) := by
  have e : -2≤a ∧ a≤2 := by
    constructor <;> nlinarith [sq_nonneg b]
  have f : -2≤b ∧ b≤2 := by
    constructor <;> nlinarith [sq_nonneg a]
  have h:=local_table ⟨(a+2).toNat,by omega⟩ ⟨(b+2).toNat,by omega⟩
      ⟨(y%5).toNat,by omega⟩
  dsimp only at h
  rw [show ((a+2).toNat:ℤ)-2=a by omega,show ((b+2).toNat:ℤ)-2=b by omega,
      show ((y%5).toNat:ℤ)=y%5 by omega] at h
  unfold distance slack at h ⊢
  rw [show x%5=(-(a+b))%5 by omega,show (y+b-2*a)%5=(y%5+b-2*a)%5 by omega]
  simpa only [Int.emod_emod] using h

lemma balance (D w : ℕ → ℤ) (k : ℕ) :
    (∑ i ∈ range k, (D i+w i-D (i+1))) =
      D 0+(∑ i ∈ range k,w i)-D k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,sum_range_succ];ring

lemma circuit (D P w : ℕ → ℤ) {k : ℕ}
    (transitions : ∀ i<k, good (D i) (D (i+1)) (P i) (P (i+1)) (w i))
    (e : D k=D 0) (f : P k=P 0) (total : (∑ i ∈ range k,w i)=5) :
    k ≤ 5 := by
  have bound : ∀ i<k, D i+w i-D (i+1) ≤ 5 := by
    intro i hi
    have h:=single_le_sum (f:=fun j => D j+w j-D (j+1))
      (fun j hj => sub_nonneg.mpr (transitions j (mem_range.mp hj)).1) (mem_range.mpr hi)
    rw [balance,e,total] at h
    dsimp only at h
    omega
  have back : ∀ j≤k, D j=0 → D 0=0 ∧ (∑ i ∈ range j,w i)=0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj hz
        have b:=bound j hj
        obtain ⟨l,r⟩:=(transitions j hj).2.1 hz |>.resolve_right (by omega)
        have h:=ih (by omega) l
        rw [sum_range_succ,h.2,r]
        exact ⟨h.1,by decide⟩
  have nz : ∀ j≤k,D j≠0 := by
    intro j hj hz
    have w0:=(back j hj hz).1
    have t:=(back k le_rfl (e.trans w0)).2
    omega
  have cmp : ∀ j≤k,(j:ℤ)+P 0 ≤ (∑ i ∈ range j,w i)+P j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        rw [sum_range_succ]
        have p:=ih (by omega)
        have q:=(transitions j hj).2.2 (nz j (by omega)) (nz _ hj)
        omega
  have t:=cmp k le_rfl
  omega

def X (u v : ℤ → ℤ) (i : ℤ) := v (i-1)-2*u (i-1)+2*(v (i-2)-u (i-2))
def Y (u v : ℤ → ℤ) (i : ℤ) := 2*(v (i-1)-u (i-1))

lemma twist (s x y : ℤ) (hs : s=1 ∨ s= -1) :
    distance (s*x) (s*y)=distance x y ∧ slack (s*x) (s*y)=slack x y := by
  rcases hs with h|h <;> subst s
  · simp
  · simp only [neg_mul,one_mul]
    unfold distance slack
    split_ifs <;> omega

theorem period_bound (u v : ℤ → ℤ) (k : ℕ) (s : ℤ)
    (hs : s=1 ∨ s= -1) (hu : ∀ i,u (i+k)=s*u i) (hv : ∀ i,v (i+k)=s*v i)
    (congruence : ∀ i,(u i+v i+v (i-1)-2*u (i-1)+2*(v (i-2)-u (i-2)))%5=0)
    (total : (∑ i ∈ range k, (u i^2+v i^2))=5) :
    k≤5 := by
  let D := fun i : ℕ => distance (X u v i) (Y u v i)
  let P := fun i : ℕ => slack (X u v i) (Y u v i)
  let w := fun i : ℕ => u i^2+v i^2
  have shiftX : X u v k=s*X u v 0 := by
    unfold X
    rw [show (k:ℤ)-1=0-1+k by ring,show (k:ℤ)-2=0-2+k by ring,hv,hu,hv,hu];ring
  have shiftY : Y u v k=s*Y u v 0 := by
    unfold Y
    rw [show (k:ℤ)-1=0-1+k by ring,hv,hu];ring
  have h : D k=D 0 ∧ P k=P 0 := by
    dsimp only [D,P,Nat.cast_zero]
    rw [shiftX,shiftY]
    exact twist _ _ _ hs
  refine circuit D P w (k:=k) ?_ h.1 h.2 total
  intro i hi
  have cost : w i≤5 := by
    rw [←total]
    exact single_le_sum (f:=w) (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mem_range.mpr hi)
  have code : (X u v i+u i+v i)%5=0 := by
    rw [show X u v i+u i+v i=
      u i+v i+v (i-1)-2*u (i-1)+2*(v (i-2)-u (i-2)) by unfold X;ring]
    exact congruence _
  have x : X u v (i+1:ℕ)=Y u v i+v i-2*u i := by
    unfold X Y
    rw [Nat.cast_add,Nat.cast_one,show (i:ℤ)+1-1=i by ring,
      show (i:ℤ)+1-2=i-1 by ring];ring
  have y : Y u v (i+1:ℕ)=2*(v i-u i) := by
    unfold Y
    rw [Nat.cast_add,Nat.cast_one,show (i:ℤ)+1-1=i by ring]
  dsimp only [D,P,w]
  rw [x,y]
  exact step code cost

#print axioms local_table
#print axioms circuit
#print axioms period_bound
end SmallPeriods
