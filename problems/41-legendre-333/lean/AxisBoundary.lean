import AxisCounts
import AxisSites

/-! Parities on the nine rows from the full sign equations and the mask action. -/
namespace Legendre.Axis
open Finset Binary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem cut (i : Binary.C) : Nine.π i = (Trip.crt i).1 := by
  have h : (i.val : Binary.C) = i := ZMod.natCast_zmod_val i
  change cut9 i = _
  nth_rw 1 [← h]
  rw [map_natCast]
  have z := congrArg (fun j : Binary.C => (Trip.crt j).1) h
  dsimp only at z
  rw [map_natCast] at z
  exact z

theorem projection (w : Word) (r : R) :
    project Nine.π w r = ∑ j : J, w (site r j) := by
  rw [project,sum_sites]
  simp only [cut,site,Trip.coords]
  rw [sum_comm]
  simp

theorem project_rev (w : Word) (r : R) :
    project Nine.π w (-r) = ∑ j : J, w (-(site r j)) := by
  rw [projection,← Equiv.sum_comp (Equiv.neg J) (fun j => w (site (-r) j))]
  exact sum_congr rfl fun j _ => congrArg w (site_neg r j)

theorem neg_range (a : Word) (i : Binary.C) : neg a i = 0 ∨ neg a i = 1 := by
  unfold neg
  split <;> simp

private theorem local_bit {x y z t : ℤ}
    (a : x=0 ∨ x=1) (b : y=0 ∨ y=1) (c : z=0 ∨ z=1) (d : t=0 ∨ t=1)
    (he : (x+y)%2=(z+t)%2) :
    (x-z)%2=((x+y)%2+(x+t)%2)%2 ∧
    (x+y-(z+t))%4=(if (x+y)%2=0 then 2*((x+t)%2) else 0) := by
  split <;> omega

def dval (a b : Word) (i : Binary.C) := (neg a i + neg b i)%2
def eval₂ (a b : Word) (i : Binary.C) := (neg a i + neg b (-i))%2

theorem deq {a b : Word} {i j : Binary.C} (h : mask a b i = mask a b j) :
    dval a b i = dval a b j := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  simpa only [Int.cast_add] using
    (show (neg a i : F) + (neg b i : F) = (neg a j : F) + (neg b j : F) from h)

theorem eeq {a b : Word} {i j : Binary.C} (h : revMask a b i = revMask a b j) :
    eval₂ a b i = eval₂ a b j := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  simpa only [Int.cast_add] using
    (show (neg a i : F) + (neg b (-i) : F) = (neg a j : F) + (neg b (-j) : F) from h)

theorem central_bits {a b : Word} (h : IsPair a b)
    (d : Shape (mask a b)) (e : Shape (revMask a b)) (r : R) :
    dval a b (site r 0) = except r ∧ eval₂ a b (site r 0) = except r := by
  obtain ⟨u,v⟩ := center h d e r
  have cast : (if r=0 then 0 else (1:F)) = ((except r:ℤ):F) := by
    by_cases hh : r=0 <;> simp [except,hh]
  have w : except r % 2=except r := by unfold except;split <;> decide
  constructor
  · refine Eq.trans ?_ w
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    rw [Int.cast_add]
    exact u.trans cast
  · refine Eq.trans ?_ w
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    rw [Int.cast_add]
    exact v.trans cast

def pc (a : Word) := project Nine.π (neg a)

theorem boundary {a b : Word} (h : IsPair a b)
    (d : Shape (mask a b)) (e : Shape (revMask a b)) (r : R) :
    pc a (-r)%2=pc a r%2 ∧
    (pc b r-rem (pc a) r)%2=0 ∧
    (pc b (-r)-rem (pc a) (-r))%4=(pc b r-rem (pc a) r)%4 := by
  let p := neg a
  let t := fun i => neg a i + neg b i
  let f := fun j : J => p (site r j)-p (-(site r j))
  let g := fun j : J => t (site r j)-t (-(site r j))
  let u := fun j : J => t (site r j)
  have local_eq (j : J) :
      f j%2=(dval a b (site r j)+eval₂ a b (site r j))%2 ∧
      g j%4=(if dval a b (site r j)=0 then 2*eval₂ a b (site r j) else 0) :=
    local_bit (neg_range a _) (neg_range b _) (neg_range a _) (neg_range b _)
      (deq (d.symmetric (site r j)).symm)
  have odd : ∀ i : J, -i=i → i=0 := by decide
  have fp := pair_off_zero odd f 2 (by
    intro j _
    have v := (local_eq j).1
    have w := (local_eq (-j)).1
    rw [deq (d.flipJ r j),eeq (e.flipJ r j)] at w
    change _ % 2 = 0
    omega)
  have gp := pair_off_zero odd g 4 (by
    intro j _
    have v := (local_eq j).2
    have w := (local_eq (-j)).2
    rw [deq (d.flipJ r j),eeq (e.flipJ r j)] at w
    change _ % 4 = 0
    by_cases z : dval a b (site r j)=0
    · rw [if_pos z] at v w
      omega
    · rw [if_neg z] at v w
      omega)
  have up := pair_off_zero odd u 2 (by
    intro j _
    have v : u (-j)%2=u j%2 := deq (d.flipJ r j)
    change _ % 2 = 0
    omega)
  have c := local_eq 0
  have cx := central_bits h d e r
  rw [cx.1,cx.2] at c
  have h0 : f 0%2=0 ∧ g 0%4=0 := by
    rcases c with ⟨f₀,g₀⟩
    split at g₀ <;> omega
  have u0 : u 0%2=except r := cx.1
  have h₁ : ∑ j, f j = pc a r - pc a (-r) := by
    unfold f pc p
    rw [sum_sub_distrib, projection _ r, project_rev]
  have h₂ : ∑ j, g j = pc a r + pc b r - (pc a (-r)+pc b (-r)) := by
    unfold g pc
    rw [sum_sub_distrib,← projection t r,← project_rev t r]
    simp only [t,proj_add]
  have h₃ : ∑ j, u j = pc a r + pc b r := by
    unfold u pc
    rw [← projection t r]
    exact proj_add ..
  rw [h₁] at fp
  rw [h₂] at gp
  rw [h₃] at up
  have h₄ : except (-r) = except r := by simp [except]
  unfold rem
  rw [h₄]
  norm_num only [Nat.cast_ofNat] at fp gp up
  omega

end
end Legendre.Axis
