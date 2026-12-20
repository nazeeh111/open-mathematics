import Counts
import RankPackets

/-! # Simultaneously centering all pattern classes in an odd interval -/

namespace Balance.Groups
open Finset

variable {n w : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem centered_classes (c : Fin n → ι)
    (hn : 101 ≤ n) (ho : n%2 = 1) (hs : ∀ j, 100 ≤ size c j) :
    CenteredClasses c (fun u => (u.val:ℤ) - (n/2:ℕ)) := by
  let k := (n-1)/12
  let l := ((n-1)%12)/2
  let p := 3*k+l-1
  let t := 2*k+1
  have hn' : n = 12*k+1+2*l := by unfold k l; omega
  have hk : 1 ≤ k := by unfold k; omega
  have hl : l ≤ 5 := by unfold l; omega
  have hp : p+1 = 3*k+l := by unfold p; omega
  have ht : t = 2*k+1 := rfl
  obtain ⟨g,pa,tr,zero⟩ := packet_partition k l hk hp ht hn'
  obtain ⟨x,y,hx,hy,tx,ty,weights⟩ := packet_counts (P:=p) (T:=t) c (by omega)
    (by omega) (by omega) (by omega) ho hs
  exact packets c _ g pa tr zero x y hx hy tx ty weights

omit [Fintype ι] in
theorem centered_nonempty (c : Fin n → ι)
    (hn : 101 ≤ n) (ho : n%2 = 1) (hs : ∀ i, 100 ≤ size c (c i)) :
    CenteredClasses c (fun u => (u.val:ℤ) - (n/2:ℕ)) := by
  classical
  let A := univ.image c
  let d (i) : A := ⟨c i,mem_image_of_mem _ (mem_univ _)⟩
  have eq (a : A) : univ.filter (fun i => d i = a) = univ.filter (fun i => c i = a.val) := by
    ext i
    simp only [mem_filter, mem_univ,true_and,Subtype.ext_iff,d]
  have cnt (j : A) : 100 ≤ size d j := by
    unfold size
    rw [eq]
    obtain ⟨i,_,hi⟩ := mem_image.mp j.property
    rw [← hi]
    exact hs i
  obtain ⟨P,h⟩ := centered_classes d hn ho cnt
  refine ⟨P,fun i a => ?_⟩
  by_cases ha : a ∈ A
  · have he := h i ⟨a,ha⟩
    rw [eq] at he
    exact he
  · apply sum_eq_zero
    intro k hk
    exact False.elim (ha (mem_image.mpr ⟨k,mem_univ _,(mem_filter.mp hk).2⟩))

/-- In one group and one interval, the assignment has no repetition in
either direction and the indicated sums for every class. Outside A the
function is irrelevant. -/
structure Band (A : Finset (Fin n)) (c : Fin n → ι) (w : ℕ) where
  put : Fin w → Fin n → Fin w
  row : ∀ r, Set.InjOn (put r) ↑A
  col : ∀ s ∈ A, Function.Injective fun r => put r s
  centered : ∀ r a, ∑ u ∈ A, (if c u = a then
    ((put r u).val:ℤ) - (w/2:ℕ) else 0) = 0

omit [Fintype ι] in
theorem make_band (A : Finset (Fin n)) (c : Fin n → ι) (hw : 101 ≤ w)
    (hodd : w%2 = 1) (ha : A.card = w)
    (closure : ∀ i ∈ A, ∀ u, c u = c i → u ∈ A)
    (hs : ∀ i, 100 ≤ size c (c i)) : Nonempty (Band A c w) := by
  classical
  let e := Finset.equivFinOfCardEq ha
  let u (j) := (e.symm j).val
  have sum {B : Type} [AddCommMonoid B] (f : Fin n → B) :
      ∑ j, f (u j) = ∑ i ∈ A, f i := by
    rw [← Finset.sum_attach A f]
    exact Equiv.sum_comp e.symm (fun j => f j.val)
  let d (j) := c (u j)
  have hc (i) : 100 ≤ size d (d i) := by
    have hi : u i ∈ A := (e.symm i).property
    have he : A.filter (fun x => c x = c (u i)) = univ.filter (fun x => c x = c (u i)) := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      exact and_iff_right_of_imp (closure (u i) hi x)
    rw [← for_perm d (Equiv.refl _) (d i)]
    change 100 ≤ ∑ j, if c (u j) = c (u i) then (1:ℕ) else 0
    rw [sum (fun x => if c x = c (u i) then (1:ℕ) else 0),sum_boole,he]
    exact hs (u i)
  obtain ⟨P,hP⟩ := centered_nonempty d hw hodd hc
  let ix (v) : Fin w := if h : v ∈ A then e ⟨v,h⟩ else ⟨0,by omega⟩
  have inv (j) : ix (u j) = j := by
    have hu : u j ∈ A := (e.symm j).property
    rw [show ix (u j) = e ⟨u j,hu⟩ from dif_pos hu]
    exact e.apply_symm_apply j
  refine ⟨⟨fun r v => P.pos r (ix v),?_,?_,?_⟩⟩
  · intro r a h1 b h2 h
    have he : ix a = ix b := (P.pos r).injective h
    change a ∈ A at h1
    change b ∈ A at h2
    simp only [ix,dif_pos h1,dif_pos h2] at he
    exact congrArg Subtype.val (e.injective he)
  · intro v _
    exact (P.col (ix v)).injective
  · intro r a
    rw [← sum]
    have h := hP r a
    rw [sum_filter] at h
    simpa only [inv,d] using h

end Balance.Groups
