import KernelComplete
import KernelWalk

/-! Process an accepted word on the transposed board. Each intermediate
set of free cells consists of the rows at and to the right of a front.
The lowest free coordinate on the transposed board is the next cut. -/

namespace PalletLoading.Waste.Sweep
open Fronts Lines Finset Word

variable {a b L W H n k x r : ℕ} {u v pre post : Front} {S : Finset Cell}

structure State (L W : ℕ) (u : Front) (S : Finset Cell) : Prop where
  range : ∀ i, i<u.length → L≤atRow u i ∧ atRow u i≤W
  free : ∀ i j, (i,j)∈S ↔ i<u.length ∧ atRow u i≤j ∧ j<W

private theorem split_rows (u : Front) (r h x : ℕ) (size : r+h≤u.length)
    (flat : ∀ i, r≤i → i<r+h → atRow u i=x) :
    ∃ pre post : Front, pre.length=r ∧ u=pre++(col x h++post) := by
  let segment := (u.drop r).take h
  have len : segment.length=h := by simp [segment]; omega
  have eq : segment=col x h := by
    apply List.ext_getElem
    · simpa [col] using len
    intro i hi hi'
    have index : i<h := by omega
    have loc := flat (r+i) (by omega) (by omega)
    rw [atRow,List.getElem?_eq_getElem (by omega : r+i<u.length),Option.getD_some] at loc
    simpa only [segment,List.getElem_take,List.getElem_drop,col,List.getElem_replicate] using loc
  refine ⟨u.take r,(u.drop r).drop h,by simp; omega,?_⟩
  rw [← eq]
  unfold segment
  rw [List.take_append_drop,List.take_append_drop]

private theorem at_block {i h : ℕ} (left : pre.length≤i) (right : i<pre.length+h) :
    atRow (pre++(col x h++post)) i=x := by
  rw [atRight left,atLeft (by simp only [col,List.length_replicate]; omega)]
  exact at_col _ (by omega)

private theorem off_block {i h y : ℕ} (outside : i<pre.length ∨ pre.length+h≤i) :
    atRow (pre++(col x h++post)) i=atRow (pre++(col y h++post)) i := by
  rcases outside with lo|hi
  · rw [atLeft lo,atLeft lo]
  have e : pre.length≤i := by omega
  rw [atRight e,atRight e,
    atRight (by simp only [col,List.length_replicate]; omega : (col x h).length≤i-pre.length),
    atRight (by simp only [col,List.length_replicate]; omega : (col y h).length≤i-pre.length)]
  simp [col]

private theorem State.update {h w : ℕ}
    (old : State L W (pre++(col x h++post)) S)
    (low : ∀ i, i<(pre++(col x h++post)).length → x≤atRow (pre++(col x h++post)) i)
    (small : x+w≤W)
    (eq : pre.length=r) :
    State x W (pre++(col (x+w) h++post)) (S \ (Box.mk r x h w).cells) := by
  have len : (pre++(col x h++post)).length=(pre++(col (x+w) h++post)).length := by
    simp [col]
  constructor
  · intro i hi
    rw [← len] at hi
    by_cases outside : i<pre.length ∨ pre.length+h≤i
    · rw [← off_block (x:=x) outside]
      exact ⟨low i hi,(old.range i hi).2⟩
    rw [at_block (by omega) (by omega)]
    omega
  · intro i j
    simp only [mem_sdiff,old.free,Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
    by_cases outside : i<pre.length ∨ pre.length+h≤i
    · rw [off_block (y:=x+w) outside]
      omega
    rw [at_block (by omega) (by omega),at_block (by omega) (by omega)]
    omega

private theorem first_low (pos : S.Nonempty) {i j : ℕ} (hit : (i,j)∈S) : (first S pos).2≤j := by
  exact min'_le (S.image Prod.snd) j (mem_image.mpr ⟨(i,j),hit,rfl⟩)

private theorem advance (s : State L W u S) (pos : S.Nonempty) {p : Box}
    (py : p.y=(first S pos).2) (pw : 0<p.w) (ph : 0<p.h)
    (fit : p.cells⊆S) :
    ∃ pre post : Front, u=pre++(col p.y p.w++post) ∧ L≤p.y ∧ p.y<W ∧
      State p.y W (pre++(col (p.y+p.h) p.w++post)) (S \ p.cells) := by
  have sz : p.x+p.w≤u.length ∧ p.y+p.h≤W := by
    have hit : (p.x+p.w-1,p.y+p.h-1)∈p.cells := by
      simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
      omega
    have facts := (s.free _ _).mp (fit hit)
    omega
  have origin := (s.free (first S pos).1 (first S pos).2).mp (first_mem pos)
  have low (i) (hi : i<u.length) : p.y≤atRow u i := by
    rcases lt_or_ge (atRow u i) W with small|large
    · rw [py]
      exact first_low pos ((s.free _ _).mpr ⟨hi,le_rfl,small⟩)
    omega
  have flat (i) (l : p.x≤i) (r : i<p.x+p.w) : atRow u i=p.y := by
    have hit : (i,p.y)∈p.cells := by
      simp only [Box.cells,Box.xs,Box.ys,mem_product,axis_mem]
      omega
    have f := (s.free _ _).mp (fit hit)
    exact le_antisymm f.2.1 (low i f.1)
  obtain ⟨pre,post,e,rfl⟩ := split_rows u _ _ _ sz.1 flat
  have left := (s.range _ origin.1).1.trans origin.2.1
  exact ⟨pre,post,rfl,by omega,by omega,s.update low sz.2 e⟩

private theorem final_front (h : State L W u ∅) : u=col W u.length := by
  apply List.ext_getElem
  · simp [col]
  intro i hi _
  have n : ¬(i,atRow u i)∈(∅:Finset Cell) := by simp
  rw [h.free] at n
  have bound := h.range i hi
  have e : atRow u i=W := by omega
  rw [atRow,List.getElem?_eq_getElem hi,Option.getD_some] at e
  simpa only [col,List.getElem_replicate] using e

theorem of_word (ha : 0<a) (hb : 0<b) (s : State L W u S) {word : List Letter}
    (ok : Word.read a b word S n=true) :
    ∃ k, word.length=n+k ∧ Walk a b L W u (col W u.length) k := by
  induction word generalizing L u S n with
  | nil =>
    simp only [Word.read,decide_eq_true_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨0,rfl,by rw [← final_front s]; exact .stop _ _ _⟩
  | cons g word ih =>
    rw [Word.read] at ok
    split at ok
    · rename_i pos
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨costle,fit⟩,next⟩ := ok
      let p := tile a b (first S pos) g
      have py : p.y=(first S pos).2 := by cases g <;> rfl
      have pw : 0<p.w := by cases g <;> simp [p,tile,ha,hb]
      have ph : 0<p.h := by cases g <;> simp [p,tile,ha,hb]
      have shape : Kind a b p.h p.w (1-cost g) := by cases g <;> constructor
      have small : cost g≤1 := by cases g <;> decide
      obtain ⟨pre,post,e,low,high,step⟩ := advance s pos py pw ph fit
      obtain ⟨k,len,tail⟩ := ih step next
      have size : (pre++(col (p.y+p.h) p.w++post)).length=u.length := by
        rw [e]
        simp [col]
      rw [size] at tail
      refine ⟨1-cost g+k,by rw [List.length_cons]; omega,?_⟩
      have whole := Walk.move low high shape tail
      rwa [← e] at whole
    · contradiction

theorem of_real (ha : 0<a) (hb : 0<b) (area : W*H=n*(a*b)+k)
    (h : RealPacks W H a b n) : Walk a b 0 W (col 0 H) (col W H) k := by
  have trans : RealPacks H W a b n := by
    obtain ⟨w,t,x,y,d,f,sep⟩ := real_iff_nat.mp h
    apply real_iff_nat.mpr
    refine ⟨t,w,y,x,?_,fun i => (f i).symm,?_⟩
    · intro i
      rcases d i with t|t
      · exact Or.inr t.symm
      · exact Or.inl t.symm
    · intro i j ne
      have := sep i j ne
      omega
  obtain ⟨word,len,ok⟩ := Word.complete ha hb ((mul_comm H W).trans area) trans
  simp only [Word.check,Bool.and_eq_true] at ok
  have start : State 0 W (col 0 H) (board H W).cells := by
    constructor
    · intro i hi
      rw [at_col _ (by simpa [col] using hi)]
      omega
    · intro i j
      simp only [board,Box.cells,Box.xs,Box.ys,mem_product,axis_mem,zero_add]
      by_cases hi : i<H
      · rw [at_col _ hi]
        simp [col,hi]
      · simp [col,hi]
  obtain ⟨t,e,path⟩ := of_word ha hb start ok.2
  rw [show t=k by omega,show (col 0 H).length=H by simp [col]] at path
  exact path

#print axioms of_word
#print axioms of_real
end PalletLoading.Waste.Sweep
