import StairTrace
import Mathlib.Tactic.SplitIfs

/-! A change of the total number of columns certifies a boundary
of at least one rectangular grid. Counting these boundaries in
different residue classes gives a lower bound on the number of grids. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open Finset

variable {ι : Type} {d s t : ℕ} {S T : Finset ι} {B : ι → Band}

private theorem rise (h : active S B s t<active S B s (t+1)) :
    ∃ i ∈ S, (B i).low=t+1 := by
  apply Classical.byContradiction
  intro bad
  apply not_le_of_gt h
  refine sum_le_sum fun i hi => ?_
  have ne : (B i).low≠t+1 := fun e => bad ⟨i,hi,e⟩
  unfold Band.load
  split_ifs <;> omega

private theorem fall (h : active S B s (t+1)<active S B s t) :
    ∃ i ∈ S, (B i).high s=t+1 := by
  apply Classical.byContradiction
  intro bad
  apply not_le_of_gt h
  refine sum_le_sum fun i hi => ?_
  have ne : (B i).high s≠t+1 := fun e => bad ⟨i,hi,e⟩
  unfold Band.load
  split_ifs <;> omega

private theorem present (h : 0<active S B s t) :
    ∃ i ∈ S, (B i).low≤t ∧ t<(B i).high s := by
  apply Classical.byContradiction
  intro bad
  apply h.ne'
  exact sum_eq_zero fun i hi => if_neg (fun e => bad ⟨i,hi,e⟩)

private theorem count_marks (f : ℕ → ℕ) (u : ι → ℕ) (inj : Function.Injective f)
    (witness : ∀ i<d, ∃ j ∈ S, u j=f i) : d≤S.card := by
  have sub : (range d).image f ⊆ S.image u := by
    intro t ht
    obtain ⟨i,mem,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr (witness i (mem_range.mp mem))
  have total := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ inj,card_range] at total

def tick (d i : ℕ) := (i+1)*(d+1)-1

theorem tick_add (d i : ℕ) : tick d i+1=(i+1)*(d+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem tick_value (d i : ℕ) : tick d i=i*(d+1)+d := by
  unfold tick
  rw [Nat.succ_mul]
  omega

theorem tick_mod (d i : ℕ) : tick d i%(d+1)=d := by
  rw [tick_value,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (Nat.lt_succ_self _)]

private theorem inject_end (d : ℕ) : Function.Injective (fun i : ℕ => tick d i+1) := by
  intro i j h
  dsimp only at h
  rw [tick_add,tick_add] at h
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h)

theorem inject_start (d : ℕ) : Function.Injective (tick d) := by
  intro i j e
  exact inject_end d (congrArg (fun x => x+1) e)

/-- Every marked row has fewer horizontal tiles and more vertical
tiles than its two neighbors. A horizontal grid is present there. -/
structure Changes (d : ℕ) (S T : Finset ι) (B : ι → Band) : Prop where
  lower : ∀ i<d, active S B d (tick d i)<active S B d (tick d i-1)
  upper : ∀ i<d, active S B d (tick d i)<active S B d (tick d i+1)
  positive : 0<active S B d d
  left : ∀ i<d, active T B (d+1) (tick d i-1)<active T B (d+1) (tick d i)
  right : ∀ i<d, active T B (d+1) (tick d i+1)<active T B (d+1) (tick d i)

theorem Changes.horizontal (hd : 0<d) (p : Changes d S T B) : d+2≤S.card := by
  classical
  let A := S.filter (fun z => d<(B z).low)
  have many : d≤A.card := by
    apply count_marks (fun i => tick d i+1) (fun z => (B z).low) (inject_end d)
    intro i hi
    obtain ⟨z,h,e⟩ := rise (p.upper i hi)
    exact ⟨z,mem_filter.mpr ⟨h,by rw [e,tick_value]; omega⟩,e⟩
  have drop := p.lower 0 hd
  rw [show tick d 0=d by simp [tick_value]] at drop
  have same : d-1+1=d := Nat.sub_add_cancel hd
  obtain ⟨i,hi,e⟩ := fall (show active S B d (d-1+1)<active S B d (d-1) by rwa [same])
  rw [same] at e
  obtain ⟨j,hj,lo,up⟩ := present p.positive
  have ne : i≠j := by intro h; subst i; omega
  have free : j ∉ A := fun h => not_lt_of_ge lo (mem_filter.mp h).2
  have old : i ∉ A := by
    intro h
    have early := (mem_filter.mp h).2
    unfold Band.high at e
    omega
  have sub : insert i (insert j A) ⊆ S :=
    insert_subset hi (insert_subset hj (filter_subset _ _))
  have size := card_le_card sub
  rw [card_insert_of_not_mem (by simp [ne,old] : i ∉ insert j A),
    card_insert_of_not_mem free] at size
  omega

theorem Changes.vertical (hd : 0<d) (p : Changes d S T B) : 2*d≤T.card := by
  classical
  let A := T.filter (fun z => (B z).low%(d+1)=d)
  let C := T.filter (fun z => (B z).low%(d+1)=0)
  have a : d≤A.card := by
    apply count_marks (tick d) (fun z => (B z).low) (inject_start d)
    intro i hi
    have equal : tick d i-1+1=tick d i := by rw [tick_value]; omega
    have h := p.left i hi
    obtain ⟨z,hz,g⟩ := rise (show active T B (d+1) (tick d i-1)<
      active T B (d+1) (tick d i-1+1) by rwa [equal])
    rw [equal] at g
    exact ⟨z,mem_filter.mpr ⟨hz,by rw [g,tick_mod]⟩,g⟩
  have c : d≤C.card := by
    apply count_marks (fun i => tick d i+1) (fun z => (B z).high (d+1)) (inject_end d)
    intro i hi
    obtain ⟨z,hz,g⟩ := fall (p.right i hi)
    have rem := congrArg (fun x => x%(d+1)) g
    dsimp only [Band.high] at rem
    rw [Nat.add_mul_mod_self_right,tick_add,Nat.mul_mod_left] at rem
    exact ⟨z,mem_filter.mpr ⟨hz,rem⟩,g⟩
  have dis : Disjoint A C := by
    rw [disjoint_left]
    intro i ha hc
    exact hd.ne' ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hc).2)
  have sub : A ∪ C ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have size := card_le_card sub
  rw [card_union_of_disjoint dis] at size
  omega

theorem Changes.minimum {n : ℕ} {S T : Finset (Fin n)} {B : Fin n → Band}
    (hd : 0<d) (p : Changes d S T B) (dis : Disjoint S T) : 3*d+2≤n := by
  have size := card_le_card (subset_univ (S ∪ T))
  rw [card_union_of_disjoint dis,card_univ,Fintype.card_fin] at size
  have x := p.horizontal hd
  have y := p.vertical hd
  omega

#print axioms Changes.horizontal
#print axioms Changes.vertical
#print axioms Changes.minimum
end PalletLoading.Support.Sampling.Profile.Stairs
