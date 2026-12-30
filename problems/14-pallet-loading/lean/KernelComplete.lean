import KernelWord

/-! Read a finite partition in the order prescribed by the verifier.
There is no coordinate guess at any step. -/

namespace PalletLoading.Waste.Word
open Finset Lines

variable {S : Finset Cell} {a b n W H K : ℕ}

private theorem singleton (a b : ℕ) (z : Cell) : (tile a b z .hole).cells={z} := by
  ext y
  simp only [tile,Box.cells,Box.xs,Box.ys,mem_product,axis_mem,mem_singleton,Prod.ext_iff]
  omega

private theorem enumeration (ha : 0<a) (hb : 0<b)
    (P : Fin n → Box) (shape : ∀ i, Shape a b (P i))
    (dis : ∀ i j, i≠j → Disjoint (P i).cells (P j).cells)
    (S : Finset Cell) (I : Finset (Fin n)) (fit : ∀ i∈I, (P i).cells⊆S) :
    ∃ w : List Letter, read a b w S I.card=true ∧
      w.length+I.card*(a*b)=S.card+I.card := by
  induction S using Finset.strongInductionOn generalizing I with
  | _ S ih =>
    by_cases pos : S.Nonempty
    · by_cases hit : ∃ i∈I, first S pos ∈ (P i).cells
      · obtain ⟨i,hi,inside⟩ := hit
        have sub := fit i hi
        have eq := corner pos sub inside
        have token : ∃ s : Letter, cost s=1 ∧ tile a b (first S pos) s=P i := by
          rcases p : P i with ⟨x,y,u,v⟩
          have dir := shape i
          rw [p] at dir eq
          simp only [Shape] at dir
          rcases dir with ⟨du,dv⟩|⟨du,dv⟩
          · exact ⟨.tall,rfl,by simp [tile,eq.1,eq.2,du,dv]⟩
          · exact ⟨.wide,rfl,by simp [tile,eq.1,eq.2,du,dv]⟩
        obtain ⟨s,one,box⟩ := token
        have smaller : S \ (P i).cells ⊂ S := by
          refine ⟨sdiff_subset,?_⟩
          intro bad
          exact (mem_sdiff.mp (bad (first_mem pos))).2 inside
        have fits (j) (mem : j∈I.erase i) : (P j).cells⊆S \ (P i).cells := by
          obtain ⟨ne,hj⟩ := mem_erase.mp mem
          intro z hz
          exact mem_sdiff.mpr ⟨fit j hj hz,disjoint_left.mp (dis j i ne) hz⟩
        obtain ⟨w,ok,count⟩ := ih _ smaller _ fits
        have dec : (I.erase i).card+1=I.card := card_erase_add_one hi
        refine ⟨s::w,?_,?_⟩
        · rw [read,dif_pos pos]
          simp only [box,one,Bool.and_eq_true,decide_eq_true_eq]
          rw [show I.card-1=(I.erase i).card by omega]
          exact ⟨⟨by omega,sub⟩,ok⟩
        · have area : (P i).cells.card=a*b := by
            rw [Box.size]
            rcases shape i with ⟨u,v⟩|⟨u,v⟩
            · rw [u,v]
            · rw [u,v,mul_comm]
          have diff : (S \ (P i).cells).card+a*b=S.card := by
            rw [← area,card_sdiff_add_card_eq_card sub]
          rw [List.length_cons,← dec,add_mul,one_mul]
          omega
      · have inside := first_mem pos
        have smaller : S \ {first S pos} ⊂ S := by
          refine ⟨sdiff_subset,?_⟩
          intro bad
          exact (mem_sdiff.mp (bad inside)).2 (mem_singleton.mpr rfl)
        have fits (i) (hi : i∈I) : (P i).cells⊆S \ {first S pos} := by
          intro z hz
          refine mem_sdiff.mpr ⟨fit i hi hz,?_⟩
          intro eq
          exact hit ⟨i,hi,(mem_singleton.mp eq) ▸ hz⟩
        obtain ⟨w,ok,count⟩ := ih _ smaller I fits
        have one : {first S pos} ⊆ S := singleton_subset_iff.mpr inside
        refine ⟨.hole::w,?_,?_⟩
        · rw [read,dif_pos pos]
          simp only [singleton,cost,Nat.sub_zero,Bool.and_eq_true,decide_eq_true_eq]
          exact ⟨⟨Nat.zero_le _,one⟩,ok⟩
        · have diff := card_sdiff_add_card_eq_card one
          rw [card_singleton] at diff
          rw [List.length_cons]
          omega
    · have empty : I=∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro i hi
        have z : ((P i).x,(P i).y)∈(P i).cells := by
          have d := shape i
          unfold Shape at d
          simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
          omega
        exact pos ⟨_,fit _ hi z⟩
      exact ⟨[],by simp [read,empty,not_nonempty_iff_eq_empty.mp pos],
        by simp [empty,not_nonempty_iff_eq_empty.mp pos]⟩

/-- Every real packing has a word, with exactly one symbol per tile
and one symbol per unused unit cell. -/
theorem complete (ha : 0<a) (hb : 0<b) (area : W*H=n*(a*b)+K)
    (h : RealPacks W H a b n) :
    ∃ w : List Letter, w.length=n+K ∧ check W H a b n K w=true := by
  obtain ⟨P,g⟩ := integer_boxes h
  have fit (i) (_ : i∈(univ : Finset (Fin n))) : (P i).cells⊆(board W H).cells := by
    intro z hz
    exact mem_product.mpr ⟨g.xL i (mem_product.mp hz).1,g.yL i (mem_product.mp hz).2⟩
  obtain ⟨w,ok,cnt⟩ := enumeration ha hb P g.dir g.sep _ univ fit
  simp only [card_univ,Fintype.card_fin] at ok
  simp only [card_univ,Fintype.card_fin,Box.size,board] at cnt
  have e : w.length=n+K := by omega
  exact ⟨w,e,by simp [check,ha,hb,area,e,ok]⟩

theorem check_iff (ha : 0<a) (hb : 0<b) (area : W*H=n*(a*b)+K) :
    RealPacks W H a b n ↔ ∃ w : List Letter, w.length=n+K ∧ check W H a b n K w=true :=
  ⟨complete ha hb area,fun ⟨_,_,h⟩ => sound h⟩

#print axioms complete
#print axioms check_iff
end PalletLoading.Waste.Word
