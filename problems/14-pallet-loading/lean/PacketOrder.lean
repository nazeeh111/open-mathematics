import PhaseCounts
import PacketProjection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Projected intervals of length 11*d+4. Their extra four residue classes
must cover two separated phases. The jumps are grouped in threes. -/
namespace PalletLoading.PacketOrder
open Finset Lines

variable {W b d x : ℕ} {G : ℕ → ℤ}

def change (G : ℕ → ℤ) (x : ℕ) : ℤ := G (x+1)-G x
def mass (G : ℕ → ℤ) (x i : ℕ) :=
  ∑ y ∈ range x, if y%11=i then change G y else 0

def totalGroups (G : ℕ → ℤ) (x : ℕ) : ℤ :=
  (mass G x 0+2)/3+(mass G x 4+2)/3

private theorem charge_step (G : ℕ → ℤ) (x i : ℕ) :
    mass G (x+1) i = mass G x i + if x%11=i then G (x+1)-G x else 0 := by
  rw [mass,sum_range_succ]
  rfl

private theorem consecutive (G : ℕ → ℤ) (x : ℕ) (hit : x%11=0 ∨ x%11=4)
    (i : ℕ) (hi : i=0 ∨ i=4) :
    mass G (x-1) i = mass G x i ∧ mass G (x-2) i = mass G x i := by
  match x with
  | 0 => simp
  | 1 => omega
  | y+2 =>
    have h0 : (y+1)%11 ≠ i := by omega
    have h1 : y%11 ≠ i := by omega
    rw [charge_step G (y+1),charge_step G y]
    simp [h0,h1,charge_step G y]

theorem rounded (start : G 0=0)
    (mono : ∀ i<W, G i ≤ G (i+1))
    (clean : ∀ i<W, 3 ∣ G i ∨ 3 ∣ G (i-1) ∨ 3 ∣ G (i-2)) :
    totalGroups G W ≤ (G W+2)/3 := by
  induction W using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simp [totalGroups,mass,start]
    | succ x =>
      have hmono : ∀ y ≤ x+1, ∀ z ≤ y, G z ≤ G y := by
        intro y hy
        induction y with
        | zero => intro z hz; rw [show z=0 by omega]
        | succ y iy =>
          intro z hz
          rcases hz.eq_or_lt with e|e
          · rw [e]
          · exact (iy (by omega) _ (by omega)).trans (mono _ (by omega))
      have prev (y : ℕ) (hy : y ≤ x) : totalGroups G y ≤ (G y+2)/3 :=
        ih y (by omega) (fun i hi => mono i (by omega)) (fun i hi => clean i (by omega))
      have up := mono x (by omega)
      by_cases hit : x%11=0 ∨ x%11=4
      · have find : ∃ z : ℕ, z ≤ x ∧ x-2 ≤ z ∧ 3 ∣ G z := by
          rcases clean x (by omega) with h|h|h
          · exact ⟨x,le_rfl,by omega,h⟩
          · exact ⟨x-1,by omega,by omega,h⟩
          · exact ⟨x-2,by omega,le_rfl,h⟩
        obtain ⟨z,lo,hi,dv⟩ := find
        have move (i : ℕ) (hi' : i=0 ∨ i=4) : mass G z i = mass G x i := by
          have e := consecutive G x hit i hi'
          rcases (show z=x ∨ z=x-1 ∨ z=x-2 by omega) with h|h|h <;> rw [h] <;> omega
        have old := prev z lo
        have le := hmono x (by omega) z lo
        unfold totalGroups at old ⊢
        rw [move 0 (.inl rfl),move 4 (.inr rfl)] at old
        rw [charge_step G x 0, charge_step G x 4]
        split_ifs <;> omega
      · have old := prev x le_rfl
        unfold totalGroups at old ⊢
        rw [charge_step G x 0, charge_step G x 4]
        split_ifs <;> omega

def arc (y i : ℕ) : ℤ :=
  if (y%11=i ∨ (y+1)%11=i ∨ (y+2)%11=i ∨ (y+3)%11=i) then 1 else 0

def load (G : ℕ → ℤ) (W i : ℕ) : ℤ :=
  ∑ y ∈ range W, change G y * arc y i

private theorem arc0 (y : ℕ) :
    1 ≤ arc y 4 + arc y 8 + arc y 10 + (if y%11=0 then 1 else 0) := by
  unfold arc
  split_ifs <;> omega

private theorem arc4 (y : ℕ) :
    1 ≤ arc y 3 + arc y 8 + arc y 10 + (if y%11=4 then 1 else 0) := by
  unfold arc
  split_ifs <;> omega

theorem end_mass (start : G 0=0) (mono : ∀ i<W, G i ≤ G (i+1)) (j r : ℕ)
    (pair : (j=0 ∧ r=4) ∨ (j=4 ∧ r=3)) :
    G W ≤ load G W r + load G W 8 + load G W 10 + mass G W j := by
  have eq : ∑ y ∈ range W, change G y = G W := by
    unfold change
    rw [sum_range_sub,start,sub_zero]
  rw [← eq]
  unfold load mass
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  have e : 1 ≤ arc y r + arc y 8 + arc y 10 + (if y%11=j then 1 else 0) := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact arc0 y
    · exact arc4 y
  have nn : 0 ≤ change G y := sub_nonneg.mpr (mono y (mem_range.mp hy))
  have h := mul_le_mul_of_nonneg_left e nn
  simpa only [mul_one,mul_add,mul_ite,mul_zero] using h

private theorem block (y d i : ℕ) (hi : i<11) :
    ∑ x ∈ axis y (11*d+4), ink 11 i x = (d : ℤ)+arc y i := by
  induction d with
  | zero =>
    have e : axis y 4 = {y,y+1,y+2,y+3} := by
      ext t
      simp only [axis_mem,mem_insert,mem_singleton]
      omega
    rw [mul_zero,zero_add,e]
    simp only [sum_insert (show y ∉ ({y+1,y+2,y+3} : Finset ℕ) by simp),
      sum_insert (show y+1 ∉ ({y+2,y+3} : Finset ℕ) by simp),
      sum_insert (show y+2 ∉ ({y+3} : Finset ℕ) by simp),sum_singleton]
    unfold ink arc
    split_ifs <;> omega
  | succ d ih =>
    have eq : axis y (11*(d+1)+4) =
        axis y (11*d+4) ∪ axis (y+(11*d+4)) 11 := by
      ext t
      simp only [axis_mem,mem_union]
      omega
    have ds : Disjoint (axis y (11*d+4)) (axis (y+(11*d+4)) 11) := by
      rw [disjoint_left]
      intro x h g
      have := axis_mem.mp h
      have := axis_mem.mp g
      omega
    rw [eq,sum_union ds,ih,ink_count,one_hit _ _ i hi]
    omega

private theorem window (G : ℕ → ℤ) (x b W : ℕ) (hx : x<W) :
    G (x+1)-G (x+1-b) =
      ∑ y ∈ range W, if x ∈ axis y b then change G y else 0 := by
  have eq : (range W).filter (fun y => x ∈ axis y b) =
      range (x+1) \ range (x+1-b) := by
    ext y
    simp only [mem_filter,mem_range,axis_mem,mem_sdiff]
    omega
  have sub : range (x+1-b) ⊆ range (x+1) :=
    range_mono (by omega)
  rw [← sum_filter, eq,sum_sdiff_eq_sub sub]
  unfold change
  rw [sum_range_sub,sum_range_sub]
  omega

theorem extras (start : G 0=0) (last : ∀ i<W, W<i+b → G (i+1)=G i)
    (len : b=11*d+4) {j : ℕ} (hj : j<11) :
    ∑ x ∈ range W, ink 11 j x * (G (x+1)-G (x+1-b)) =
    (d:ℤ)*G W + load G W j := by
  have eq : ∑ y ∈ range W, change G y = G W := by
    unfold change
    rw [sum_range_sub,start,sub_zero]
  rw [← eq,mul_sum,load,← sum_add_distrib]
  calc
    _ = ∑ x ∈ range W, ∑ y ∈ range W,
          if x ∈ axis y b then ink 11 j x * change G y else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [window G x b W (mem_range.mp hx),mul_sum]
      exact sum_congr rfl fun _ _ => by split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      by_cases he : y+b≤W
      · have ry : (range W).filter (fun x => x ∈ axis y b) = axis y b := by
          ext x
          simp only [mem_filter,mem_range,axis_mem]
          omega
        rw [← sum_filter,ry,← sum_mul,len,block y d j hj]
        ring
      · have zero : change G y=0 := sub_eq_zero.mpr (last _ (mem_range.mp hy) (by omega))
        simp [zero]

def pos (G : ℕ → ℤ) (x : ℕ) (b v : ℕ) : ℤ :=
  (v:ℤ)-5+(G (x+1)-G (x+1-b))

theorem impossible {n H m : ℕ} {Z : Fin n → Box} (g : Good Z W H 11 b)
    (len : b=11*d+4) (wide : W=8+11*m)
    (start : G 0=0) (last : ∀ i<W, W<i+b → G (i+1)=G i)
    (mono : ∀ i<W, G i ≤ G (i+1))
    (u : ℤ) (unit : u ≤ 3) (final : G W=3*u)
    (v : (total Z 11:ℤ) = 5*m+3-u-d*G W)
    (paid : (∑ x ∈ range W, max 0 (pos G x b (count Z x 11))) ≤ 3-u)
    (clean : u=3 → ∀ i<W, 3 ∣ G i ∨ 3 ∣ G (i-1) ∨ 3 ∣ G (i-2)) :
    False := by
  have size (j : ℕ) (hj : j<11) :
      (∑ x ∈ range W, ink 11 j x * pos G x b (count Z x 11)) =
      3-u+load G W j - (if j<8 then 5 else 0) := by
    let T := res 11 j (axis 0 W)
    have axis0 : range W = axis 0 W := by ext; simp [axis_mem]
    have c := residue_count hj W
    rw [wide, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide)] at c
    have x1 : (∑ x ∈ range W, ink 11 j x * ((count Z x 11 : ℤ) - 5)) =
        (total Z 11:ℤ) - (T.card:ℤ)*5 := by
      rw [axis0]
      unfold ink
      simp only [ite_mul,one_mul,zero_mul,← sum_filter,sum_sub_distrib]
      rw [← Nat.cast_sum]
      have hv : ∑ x ∈ T, count Z x 11 = total Z 11 := g.count_total hj
      rw [show ((axis 0 W).filter fun x => x%11=j) = T by rfl,
        hv,sum_const,nsmul_eq_mul]
    simp only [pos,mul_add,sum_add_distrib]
    rw [x1,extras start last len hj,v]
    have ct : (T.card:ℤ)=(m:ℤ)+if j<8 then 1 else 0 := by
      unfold T
      rw [wide]
      norm_num at c ⊢
      exact c
    rw [ct]
    split <;> ring
  have non (j : ℕ) : 0 ≤ load G W j := by
    apply sum_nonneg
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr (mono i (mem_range.mp hi))) (by unfold arc; split <;> omega)
  have both :
      (∑ x ∈ range W, ink 11 8 x * pos G x b (count Z x 11)) +
      (∑ x ∈ range W, ink 11 10 x * pos G x b (count Z x 11)) ≤ 3-u := by
    apply le_trans _ paid
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold ink
    split_ifs <;> simp only [one_mul,zero_mul] <;> omega
  rw [size 8 (by decide),size 10 (by decide),if_neg (by decide : ¬8<8),
     if_neg (by decide : ¬10<8)] at both
  have nn := non 8
  have nn' := non 10
  have endeq : u=3 := by omega
  have sp (j : ℕ) (hj : j<8) : load G W j ≤ 5 := by
    have r := size j (by omega)
    rw [if_pos hj] at r
    have b1 : (∑ x ∈ range W, ink 11 j x * pos G x b (count Z x 11)) ≤ 3-u := by
      apply le_trans _ paid
      refine sum_le_sum fun x _ => ?_
      unfold ink
      split <;> simp only [one_mul,zero_mul] <;> omega
    omega
  have l3 := sp 3 (by decide)
  have l4 := sp 4 (by decide)
  have m0 := end_mass start mono 0 4 (.inl ⟨rfl,rfl⟩)
  have m4 := end_mass start mono 4 3 (.inr ⟨rfl,rfl⟩)
  have sum := rounded start mono (clean endeq)
  unfold totalGroups at sum
  omega

#print axioms impossible

end PalletLoading.PacketOrder
