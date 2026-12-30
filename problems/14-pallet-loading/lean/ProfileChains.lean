import ProfileRanks

/-! Greedy assignment of the selected time intervals to P chains.
Remove an interval starting last, color the rest, and return it to a
chain unused at its start. Each chain gives one feasible height profile. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Lines

variable {ι : Type} {a b m P R H : ℕ} {S C D T : Finset ι} {y : ι → ℕ}

def Present (S : Finset ι) (y d : ι → ℕ) (t : ℕ) :=
  S.filter fun i => y i≤t ∧ t<y i+d i

theorem chains (hp : 0<P) (S : Finset ι) (y d : ι → ℕ)
    (pos : ∀ i ∈ S, 0<d i) (bound : ∀ t, (Present S y d t).card≤P) :
    ∃ f : ι → Fin P, ∀ i ∈ S, ∀ j ∈ S, i≠j → f i=f j →
      y i+d i≤y j ∨ y j+d j≤y i := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases non : S.Nonempty
  · obtain ⟨i,mem,last⟩ := exists_max_image S y non
    let U := S.erase i
    have sub : U⊂S := erase_ssubset mem
    have less (t) : Present U y d t ⊆ Present S y d t := by
      intro j h
      exact mem_filter.mpr ⟨sub.1 (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    obtain ⟨f,F⟩ := ih U sub (fun j h => pos _ (sub.1 h))
      (fun t => (card_le_card (less t)).trans (bound t))
    let A := Present U y d (y i)
    have strict : A ⊂ Present S y d (y i) := by
      refine ⟨less _,?_⟩
      intro err
      have k : i ∈ Present S y d (y i) :=
        mem_filter.mpr ⟨mem,le_rfl,Nat.lt_add_of_pos_right (pos i mem)⟩
      exact (mem_erase.mp (mem_filter.mp (err k)).1).1 rfl
    have few : (A.image f).card < (univ : Finset (Fin P)).card := by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le ((card_lt_card strict).trans_le (bound _))
    obtain ⟨r,_,free⟩ := not_subset.mp (fun h => (not_le.mpr few) (card_le_card h))
    have early (j) (hj : j ∈ S) (ne : j≠i) (same : f j=r) : y j+d j≤y i := by
      apply le_of_not_gt
      intro bad
      exact free (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_erase.mpr ⟨ne,hj⟩,last j hj,bad⟩,same⟩)
    refine ⟨fun j => if j=i then r else f j,?_⟩
    intro j hj k hk ne same
    dsimp only at same
    by_cases a : j=i
    · subst j
      rw [if_pos rfl,if_neg ne.symm] at same
      exact Or.inr (early k hk ne.symm same.symm)
    by_cases b : k=i
    · subst k
      rw [if_neg a,if_pos rfl] at same
      exact Or.inl (early j hj a same)
    rw [if_neg a,if_neg b] at same
    exact F j (mem_erase.mpr ⟨a,hj⟩) k (mem_erase.mpr ⟨b,hk⟩) ne same
  · exact ⟨fun _ => ⟨0,hp⟩,fun i hi => (non ⟨i,hi⟩).elim⟩

private def part (S : Finset ι) (f : ι → Fin P) (p : Fin P) :=
  S.filter fun i => f i=p

private theorem total (S : Finset ι) (f : ι → Fin P) :
    ∑ p, (part S f p).card=S.card := by
  calc
    _ = ∑ p, ∑ _ ∈ part S f p, (1:ℕ) := by simp
    _ = _ := by
      unfold part
      simp_rw [sum_filter]
      rw [sum_comm]
      simp [sum_ite_eq]

private theorem groups [DecidableEq ι] (hp : 0<P) (ha : 0<a) (hb : 0<b)
    (sep : Disjoint C T) (hor : ∀ i ∈ C, y i+a≤H) (ver : ∀ i ∈ T, y i+b≤H)
    (bound : ∀ t, (live C y a t).card+(live T y b t).card≤P) :
    ∃ u v : Fin P → ℕ, (∀ p, u p*b+v p*a≤H) ∧
      (∑ p, u p)=T.card ∧ (∑ p, v p)=C.card := by
  let d (i : ι) := if i ∈ C then a else b
  have pos (i) (_ : i ∈ C ∪ T) : 0<d i := by unfold d; split <;> assumption
  have cap (t) : (Present (C ∪ T) y d t).card≤P := by
    have e : Present (C ∪ T) y d t=live C y a t ∪ live T y b t := by
      ext i
      by_cases c : i ∈ C
      · have n := disjoint_left.mp sep c
        simp [Present,live,d,c,n]
      · simp [Present,live,d,c]
    rw [e]
    exact (card_union_le _ _).trans (bound t)
  obtain ⟨f,assign⟩ := chains hp _ _ _ pos cap
  refine ⟨fun p => (part T f p).card,fun p => (part C f p).card,?_,total _ f,total _ f⟩
  intro p
  let A := part T f p
  let B := part C f p
  let I (i : ι) := axis (y i) (d i)
  have member (i) (h : i ∈ A ∪ B) : i ∈ C ∪ T ∧ f i=p := by
    rcases mem_union.mp h with h|h
    · exact ⟨mem_union_right _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · exact ⟨mem_union_left _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hs (i) (h : i ∈ C ∪ T) : y i+d i≤H := by
    unfold d
    split
    · next g => exact hor i g
    · next g => exact ver i ((mem_union.mp h).resolve_left g)
  have sub : (A ∪ B).biUnion I ⊆ axis 0 H := by
    intro t ht
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ht
    have := hs i (member i hi).1
    simp only [I,axis_mem] at hit ⊢
    omega
  have dis : (↑(A ∪ B) : Set ι).PairwiseDisjoint I := by
    intro i hi j hj ne
    obtain ⟨ic,ip⟩ := member i hi
    obtain ⟨jc,jp⟩ := member j hj
    have s := assign i ic j jc ne (ip.trans jp.symm)
    change Disjoint (I i) (I j)
    rw [disjoint_left]
    intro t a b
    simp only [I,axis_mem] at a b
    omega
  have AB : Disjoint A B := sep.symm.mono (filter_subset _ _) (filter_subset _ _)
  have ca (i) (h : i ∈ A) : (I i).card=b := by
    have n := disjoint_left.mp sep.symm (mem_filter.mp h).1
    simp [I,d,n]
  have cb (i) (h : i ∈ B) : (I i).card=a := by simp [I,d,(mem_filter.mp h).1]
  have count := card_le_card sub
  rw [card_biUnion dis,axis_card,sum_union AB,sum_congr rfl ca,sum_congr rfl cb,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at count
  exact count

theorem Timeline.profiles [LinearOrder ι] (f : Timeline a b P R H C D y)
    (ha : 0<a) (hb : 0<b) (hm : 0<m) (hp : 0<P)
    (mode : R=m*P ∨ R=m*P+1 ∧ ∀ t, (live D y b t).card<R) :
    ∃ u v : Fin P → ℕ, (∀ p, u p*b+v p*a≤H) ∧ (∑ p, v p)=C.card ∧
      D.card≤m*∑ p, u p ∧ m*(∑ p, u p)<D.card+m := by
  obtain ⟨T,sub,lo,hi,thin⟩ := f.select hm hp mode
  obtain ⟨u,v,h,total,other⟩ := groups hp ha hb (f.dis.mono_right sub) f.hor
    (fun i h => f.ver i (sub h)) thin
  exact ⟨u,v,h,other,by rw [total]; exact lo,by rw [total]; exact hi⟩

#print axioms chains
#print axioms Timeline.profiles
end PalletLoading.Support.Sampling.Profile
