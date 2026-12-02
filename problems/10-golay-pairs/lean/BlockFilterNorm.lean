import BlockFilterCore

namespace BlockFilterCore
open QuarticBlock FilterLanguage Golay

private def total (n : Nat) (f : Nat → Int) := ((List.range n).map f).sum
private theorem snoc (xs : List Int) (a : Int) : (xs++[a]).sum=xs.sum+a := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih,Int.add_assoc]
private theorem next_total (n : Nat) (f : Nat → Int) : total (n+1) f=total n f+f n := by
  simp [total,List.range_succ,snoc]
private theorem ext_total {n : Nat} {f g : Nat → Int} (h : ∀ i, i<n → f i=g i) :
    total n f=total n g := by
  apply congrArg List.sum;apply List.map_congr_left;intro i hi;exact h i (List.mem_range.mp hi)
private theorem zero_total (n : Nat) : total n (fun _ => 0)=0 := by
  induction n with | zero => rfl | succ n ih => simp [next_total,ih]
private theorem single (n t : Nat) (f : Nat → Int) :
    total n (fun i=>if i=t then f i else 0) = if t<n then f t else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [next_total,ih]
    by_cases eq : n=t
    · subst t; simp
    · by_cases h : t<n
      · simp [h,eq,show t<n+1 by omega]
      · simp [h,eq,show ¬t<n+1 by omega]

/-- Single-index form of the exact Gram coefficient. -/
def fastGram (w : Nat) (u v : Col) (l : Int) :=
  total w fun i =>
    let j := (i:Int)+l
    if 0≤j ∧ j<w then dot (u i) (v j.toNat) else 0

theorem gram_fast (w : Nat) (u v : Col) (l : Int) : gram w u v l=fastGram w u v l := by
  apply ext_total
  intro i hi
  let j := (i:Int)+l
  change total w (fun t => if (t:Int)-i=l then dot (u i) (v t) else 0) =
    if 0≤j ∧ j<w then dot (u i) (v j.toNat) else 0
  by_cases pos : 0≤j
  · calc
      _=total w (fun t => if t=j.toNat then dot (u i) (v t) else 0) := by
        apply ext_total; intro t ht
        by_cases eq : t=j.toNat
        · have h : (t:Int)-i=l := by dsimp [j] at *;omega
          rw [if_pos h, if_pos eq, eq]
        · simp [eq,show (t:Int)-i≠l by dsimp [j] at *;omega]
      _=_ := by
        rw [single]
        by_cases lt : j<w
        · simp [pos,lt,show j.toNat<w by omega]
        · simp [pos,lt,show ¬j.toNat<w by omega]
  · rw [if_neg (by omega)]
    calc
      _=total w (fun _=>0) := by
        apply ext_total;intro t ht;simp [show (t:Int)-i≠l by dsimp [j] at pos;omega]
      _=_ := zero_total w

private theorem outside (w : Nat) (u v : Col) (l : Int) (out : l ≤ -(w:Int) ∨ (w:Int) ≤ l) :
    fastGram w u v l=0 := by
  unfold fastGram
  calc
    _=total w (fun _=>0) := by
      apply ext_total;intro i hi;simp [show ¬(0≤(i:Int)+l ∧ (i:Int)+l<w) by omega]
    _=_ := zero_total w

def gramCheck (w : Nat) (c : Code) : Bool := (List.range (2*w-1)).all fun i =>
  let l : Int := (i:Int)-(w-1:Nat)
  let d : Int := if l=0 then w else 0
  decide (fastGram w c.u c.u l=d ∧ fastGram w c.v c.v l=d ∧
    fastGram w c.u c.v l=0 ∧ fastGram w c.v c.u l=0)

theorem checked_gram (w : Nat) (hw : 0<w) (c : Code) (h : gramCheck w c=true) :
    unitGram w (w:Int) c.u c.v := by
  intro l
  simp only [gram_fast]
  by_cases inside : -(w:Int)<l ∧ l<w
  · let j := (l+(w-1:Nat)).toNat
    have hj : j<2*w-1 := by dsimp [j];omega
    have eq : (j:Int)-(w-1:Nat)=l := by dsimp [j];omega
    have row := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    simpa only [decide_eq_true_eq,eq] using row
  · have out : l ≤ -(w:Int) ∨ (w:Int) ≤ l := by omega
    simp [outside w _ _ l out,show l≠0 by omega]

private theorem blen (s : Scheme) (a : Letter) : (block s a).length=s.width := by simp [block]

private theorem flen (s : Scheme) (outer : List Letter) :
    (outer.flatMap (block s)).length=outer.length*s.width := by
  induction outer with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons,List.length_append,blen,ih,List.length_cons,Nat.succ_mul];omega

private theorem atFlat (s : Scheme) (ow : List Letter) (i r : Nat) (hi : i<ow.length)
    (hr : r<s.width) : (ow.flatMap (block s))[i*s.width+r]?=(block s ow[i])[r]? := by
  induction ow generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      exact List.getElem?_append_left (by simpa only [blen] using hr)
    | succ i =>
      have h : (block s a).length ≤ (i+1)*s.width+r := by rw [blen,Nat.succ_mul];omega
      rw [List.getElem?_append_right h,blen,Nat.succ_mul,show i*s.width+s.width+r-s.width=i*s.width+r by omega]
      exact ih i (by simpa using hi)

private theorem signs_actual (x y : Int) (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) :
    signs (digit (letter (x,y)))=(x,y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

private theorem binLetters : ∀ a : Letter,
    ((signs (digit a)).1=1 ∨ (signs (digit a)).1= -1) ∧
    ((signs (digit a)).2=1 ∨ (signs (digit a)).2= -1) := by decide

private theorem signs_block (c : Code) (a : Letter) (r : Nat) :
    let p := signs (digit a)
    let z := combine p.1 p.2 (c.u r) (c.v r)
    signs (digit (letter z))=z := by
  have h := binLetters a
  dsimp only
  apply signs_actual
  all_goals
    cases h0 : c.selectU.testBit r <;> cases h1 : c.rowOne.testBit r <;>
      cases h2 : c.rowTwo.testBit r <;> simp [Code.u,Code.v,Code.sign,combine,h0,h1,h2] <;> omega

private theorem agree_corr (n k : Nat) (f g : Row) (h : ∀ i, i<n → f i=g i) :
    corr n k f=corr n k g := by
  unfold corr;apply congrArg List.sum;apply List.map_congr_left
  intro i hi;have inr:=List.mem_range.mp hi;rw [h i (by omega),h (i+k) (by omega)]

/-- Descent from an actual ordinary binary complementary pair and a decoded
finite block word. The input rows need agree with the word only inside n. -/
theorem descend (s : Scheme) (hw : 0<s.width) (n : Nat) (x y : Row)
    (hx : binary n x) (hy : binary n y) (comp : complementary n x y)
    (hg : unitGram s.width (s.width:Int) s.code.u s.code.v) (ow : List Letter)
    (form : (rowLetters n x y).map digit=ow.flatMap (block s)) :
    ∃ m, n=m*s.width ∧ ∃ e f, binary m e ∧ binary m f ∧ complementary m e f := by
  have len := congrArg List.length form
  simp only [rowLetters,rowPairs,List.length_map,List.length_range,flen] at len
  let p := fun i : Nat => signs (digit (ow[i]?.getD 0))
  let e : Row := fun i => (p i).1
  let f : Row := fun i => (p i).2
  let out := expand s.width s.code.u s.code.v e f
  have matchRows (j : Nat) (hj : j<n) : (x j,y j)=out j := by
    let i := j/s.width
    let r := j%s.width
    have hi : i<ow.length := (Nat.div_lt_iff_lt_mul hw).mpr (len ▸ hj)
    have hr : r<s.width := Nat.mod_lt _ hw
    have idx : i*s.width+r=j := by dsimp [i,r];rw [Nat.mul_comm,Nat.div_add_mod]
    have eq := congrArg (fun z : List Nat => z[j]?) form
    change ((rowLetters n x y).map digit)[j]?=(ow.flatMap (block s))[j]? at eq
    have held : ((rowLetters n x y).map digit)[j]?=some (digit (letter (x j,y j))) := by
      simp [rowLetters,rowPairs,List.getElem?_eq_getElem (show j<(List.range n).length by simpa using hj),List.getElem_range]
    rw [held,←idx,atFlat _ _ _ _ hi hr] at eq
    rw [idx] at eq
    have rb : (block s ow[i])[r]?=some (digit (letter
         (combine (signs (digit ow[i])).1 (signs (digit ow[i])).2 (s.code.u r) (s.code.v r)))) := by
      simp [block,List.getElem?_eq_getElem (show r<(List.range s.width).length by simpa using hr),List.getElem_range]
    rw [rb] at eq
    have se := congrArg signs (Option.some.inj eq)
    rw [signs_actual _ _ (hx j hj) (hy j hj),signs_block] at se
    change (x j,y j)=combine (p i).1 (p i).2 (s.code.u r) (s.code.v r)
    simpa [p,List.getElem?_eq_getElem hi] using se
  refine ⟨ow.length,len,e,f, fun i _ => (binLetters (ow[i]?.getD 0)).1,
    fun i _ => (binLetters (ow[i]?.getD 0)).2,?_⟩
  apply (complementary_iff ow.length s.width hw _ (by omega) s.code.u s.code.v e f hg).mp
  intro k hk hk'
  have q := comp k hk (len ▸ hk')
  have a := agree_corr n k x (fun j => (out j).1) (fun j hj => congrArg Prod.fst (matchRows _ hj))
  have b := agree_corr n k y (fun j => (out j).2) (fun j hj => congrArg Prod.snd (matchRows _ hj))
  change corr (ow.length*s.width) k (fun j=>(out j).1)+corr (ow.length*s.width) k (fun j=>(out j).2)=0
  rw [←len,←a,←b]
  exact q

#print axioms descend
end BlockFilterCore
