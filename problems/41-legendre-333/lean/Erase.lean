import EraseData
import EraseOrbit

/-! The order-four test after deleting constant triples. -/
namespace Legendre.Erase
open Finset

def erased (x : ZMod 333 → ℤ) (i : ZMod 333) : ℤ :=
  if x i = x (i+111) ∧ x i = x (i+222) then 0 else x i

def step (x : ZMod 333 → ℤ) (i : ZMod 333) : ℤ := neg x i - neg x (i+111)

theorem step_erased (x : ZMod 333 → ℤ) : step (erased x) = step x := by
  funext i
  have h : x i = x (i+111) ∧ x i = x (i+222) ↔
      x (i+111) = x (i+222) ∧ x (i+111) = x i :=
    ⟨fun u => ⟨u.1.symm.trans u.2,u.1.symm⟩,fun u => ⟨u.2.symm,u.2.symm.trans u.1⟩⟩
  unfold step neg erased
  rw [add_assoc i 111 111, add_assoc i 111 222,
      show (111:ZMod 333)+111=222 by decide, show (111:ZMod 333)+222=0 by decide, add_zero]
  by_cases e : x i = x (i+111) ∧ x i = x (i+222)
  · rw [if_pos e, if_pos (h.mp e), e.1, sub_self, sub_self]
  · rw [if_neg e, if_neg (mt h.mpr e)]

theorem invariant {x : ZMod 333 → ℤ} (h : Fixed (erased x) 154) :
    Fixed (step x) 154 := by
  rw [← step_erased]
  intro i
  have e : 154*i+111 = (154:ZMod 333)*(i+111) := by
    rw [mul_add, show (154:ZMod 333)*111=111 by decide]
  unfold step neg
  rw [e,h i,h (i+111)]

def z (x : ZMod 333 → ℤ) := project π (step x)

theorem twice {x : ZMod 333 → ℤ} (sg : ∀ i, x i = 1 ∨ x i = -1) (t : ZMod 9) :
    -2 * z x t = project π x t - project π x (t+3) := by
  have shift : project π x (t+3) =
      ∑ i, if π i = t then x (i+111) else 0 := by
    have e := Equiv.sum_comp (Equiv.addRight (111:ZMod 333))
      (fun i => if π i = t+3 then x i else 0)
    rw [project, ← e]
    refine sum_congr rfl fun i _ => ?_
    change (if π (i+111) = t+3 then x (i+111) else 0) = _
    simp only [map_add, show π 111 = 3 by decide, add_left_inj]
  rw [shift]
  change -2 * (∑ i, if π i = t then step x i else 0) =
    (∑ i, if π i = t then x i else 0) - _
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : π i = t
  · rw [if_pos hi, if_pos hi, if_pos hi, bit_rep sg i, bit_rep sg (i+111)]
    unfold step
    ring
  · rw [if_neg hi, if_neg hi, if_neg hi, mul_zero, sub_zero]

theorem change_corr (x : ZMod 9 → ℤ) (s : ZMod 9) :
    corr (fun i => x i - x (i+3)) s =
      2*corr x s - corr x (s+3) - corr x (s-3) := by
  have aux (d : ZMod 9) :
      (∑ i, x (i+3) * x (i+3+d)) = corr x d :=
    Equiv.sum_comp (Equiv.addRight 3) (fun i => x i * x (i+d))
  have eq : ∀ i s : ZMod 9, i+s+3=i+3+s ∧ i+3+(s-3)=i+s := by decide
  calc
    _ = ∑ i, (x i * x (i+s) - x i * x (i+(s+3)) - x (i+3) * x (i+3+(s-3)) +
            x (i+3) * x (i+3+s)) := by
          apply sum_congr rfl
          intro i _
          dsimp only
          rw [(eq i s).2, ← add_assoc i s 3, (eq i s).1]
          ring
    _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, aux, aux]
          unfold corr
          ring

theorem scale {x : ZMod 333 → ℤ} (sg : ∀ i, x i = 1 ∨ x i = -1) (s : ZMod 9) :
    4*corr (z x) s = 2*corr (project π x) s - corr (project π x) (s+3) -
        corr (project π x) (s-3) := by
  rw [← change_corr, corr, corr, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← twice sg, ← twice sg]
  ring

theorem scores {a b : ZMod 333 → ℤ} (h : IsPair a b) (s : ZMod 9) :
    4*(corr (z a) s + corr (z b) s) =
    2*(if s=0 then 668 else 0) - (if s+3=0 then 668 else 0) - (if s-3=0 then 668 else 0) := by
  rw [mul_add,scale (fun i => (h.1 i).1),scale (fun i => (h.1 i).2)]
  have t := Nine.pair h s
  have u := Nine.pair h (s+3)
  have v := Nine.pair h (s-3)
  change corr (project π a) s + corr (project π b) s = _ at t
  change corr (project π a) (s+3) + corr (project π b) (s+3) = _ at u
  change corr (project π a) (s-3) + corr (project π b) (s-3) = _ at v
  linarith

theorem reduce9 {x : ZMod 333 → ℤ} (h : Fixed (step x) 154) :
    ok (corr (z x) 0) (corr (z x) 1) (corr (z x) 4) := by
  let f : ZMod 9 → Fin 2 := fun i => if x (idx (i,none)) = -1 then 1 else 0
  let d : ZMod 9 → ℤ := fun i => readBit (f i) - readBit (f (i+3))
  let k : ZMod 9 → ℤ := fun i => ∑ j : Fin 9, step x (idx (i,some (j,0)))
  have negbit (i : ZMod 9) : neg x (idx (i,none)) = readBit (f i) := by
    simp only [neg, f, readBit]
    split <;> rfl
  have rep (i) : z x i = d i + 4*k i := by
    rw [z,shape _ h]
    unfold step
    rw [center_step,negbit,negbit]
    rfl
  have energy : corr (z x) 0 =
      corr d 0 + 8*∑ i, (k i*d i + 2*k i*k i) := by
    simp only [corr, add_zero, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [rep]
    ring
  have reduce (s : ZMod 9) : corr (z x) s =
      corr d s + 4*∑ i, (k i*d (i+s)+d i*k (i+s)+4*k i*k (i+s)) := by
    simp only [corr, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [rep,rep]
    ring
  have small : ok (corr d 0) (corr d 1) (corr d 4) := central f
  rw [energy,reduce 1,reduce 4]
  unfold ok at small ⊢
  omega

theorem noFourthStep {a b : ZMod 333 → ℤ} (h : IsPair a b)
    (ha : Fixed (step a) 154) (hb : Fixed (step b) 154) : False := by
  have e := scores h 0
  have f := scores h 1
  have g := scores h 4
  simp only [if_true, if_pos (rfl : (0:ZMod 9)=0), if_neg (show (1:ZMod 9) ≠ 0 by decide),
    if_neg (show (4:ZMod 9) ≠ 0 by decide),
    if_neg (show (0:ZMod 9)+3 ≠ 0 by decide), if_neg (show (0:ZMod 9)-3 ≠ 0 by decide),
    if_neg (show (1:ZMod 9)+3 ≠ 0 by decide), if_neg (show (1:ZMod 9)-3 ≠ 0 by decide),
    if_neg (show (4:ZMod 9)+3 ≠ 0 by decide), if_neg (show (4:ZMod 9)-3 ≠ 0 by decide)] at e f g
  have e' : corr (z a) 0 + corr (z b) 0 = 334 := by linarith
  have f' : corr (z a) 1 + corr (z b) 1 = 0 := by linarith
  have g' : corr (z a) 4 + corr (z b) 4 = 0 := by linarith
  exact combine (reduce9 ha) (reduce9 hb) (by rw [e']; decide) (by rw [f']; decide) (by rw [g']; decide)

/-- No symmetry is imposed on the signs of any constant triple. -/
theorem noFourth {a b : ZMod 333 → ℤ} (h : IsPair a b)
    (f : Common (erased a) (erased b) 154) : False :=
  noFourthStep h (invariant f.1) (invariant f.2)

end Legendre.Erase
