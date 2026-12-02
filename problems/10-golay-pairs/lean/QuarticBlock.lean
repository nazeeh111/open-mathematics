import Golay

namespace QuarticBlock
open Golay

/-- Integer sums over consecutive positions. -/
private def s (n : Nat) (f : Nat → Int) := ((List.range n).map f).sum

private theorem snoc (l : List Int) (x : Int) : (l ++ [x]).sum = l.sum+x := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, Int.add_assoc]

private theorem succ_s (n : Nat) (f : Nat → Int) : s (n+1) f = s n f + f n := by
  simp [s,List.range_succ,snoc]

private theorem congr_s {n : Nat} {f g : Nat → Int} (h : ∀ i, i<n → f i=g i) :
    s n f=s n g := by
  unfold s
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

private theorem add_s (n : Nat) (f g : Nat → Int) :
    s n (fun i => f i+g i)=s n f+s n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [succ_s,ih]; omega

private theorem scale_s (n : Nat) (c : Int) (f : Nat → Int) :
    s n (fun i => c*f i) = c*s n f := by
  induction n with
  | zero => simp [s]
  | succ n ih => simp only [succ_s,ih,Int.mul_add]

private theorem zero_s (n : Nat) : s n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [succ_s,ih]

private theorem join_s (a b : Nat) (f : Nat → Int) :
    s (a+b) f = s a f+s b (fun i => f (a+i)) := by
  induction b with
  | zero => simp [s]
  | succ b ih => rw [Nat.add_succ,succ_s,ih,succ_s]; omega

private theorem blocks_s (m w : Nat) (f : Nat → Int) :
    s (m*w) f = s m (fun j => s w (fun r => f (j*w+r))) := by
  induction m with
  | zero => simp [s]
  | succ m ih => rw [Nat.succ_mul,join_s,ih,succ_s]

private theorem commute_s (a b : Nat) (f : Nat → Nat → Int) :
    s a (fun i => s b (f i)) = s b (fun j => s a (fun i => f i j)) := by
  induction a with
  | zero => change 0 = s b (fun _ => 0); rw [zero_s]
  | succ a ih => simp only [succ_s,add_s,ih]

private theorem point_s (n t : Nat) (f : Nat → Int) :
    s n (fun j => if t=j then f j else 0) = if t<n then f t else 0 := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [succ_s,ih]
    by_cases h : t=n
    · subst t; simp
    · by_cases lt : t<n
      · simp [lt,h,show t<n+1 by omega]
      · simp [lt,h,show ¬t<n+1 by omega]

private theorem truncate_s (n k : Nat) (f : Nat → Int) :
    s n (fun i => if i+k<n then f i else 0)=s (n-k) f := by
  let cut := n-k
  let g := fun i => if i+k<n then f i else 0
  have h : n=cut+(n-cut) := by dsimp [cut];omega
  change s n g=s cut f
  calc
    _ = s (cut+(n-cut)) g := congrArg (fun j => s j g) h
    _ = s cut g + s (n-cut) (fun i => g (cut+i)) := join_s ..
    _ = s cut f + s (n-cut) (fun _=>0) := by
      congr 1
      · apply congr_s; intro i hi; simp [g,show i+k<n by dsimp [cut] at hi; omega]
      · apply congr_s; intro i hi; simp [g,show ¬cut+i+k<n by dsimp [cut];omega]
    _ = _ := by rw [zero_s,Int.add_zero]

/-- Two component coefficient vectors. The two block columns can have zeros. -/
abbrev Col := Nat → Int × Int
def dot (a b : Int × Int) : Int := a.1*b.1+a.2*b.2
def lag (n k : Nat) (v : Col) : Int :=
  s n fun i => s n fun j => if i+k=j then dot (v i) (v j) else 0

theorem lag_eq_corr (n k : Nat) (v : Col) :
    lag n k v = corr n k (fun i => (v i).1)+corr n k (fun i => (v i).2) := by
  unfold lag
  have h : (s n fun i => s n fun j => if i+k=j then dot (v i) (v j) else 0) =
      (s n fun i => if i+k<n then dot (v i) (v (i+k)) else 0) :=
    congr_s (fun i _ => point_s n (i+k) (fun j => dot (v i) (v j)))
  rw [h,truncate_s]
  unfold dot
  rw [add_s]
  rfl

/-- The coefficient at signed displacement l in the block Gram polynomial. -/
def gram (w : Nat) (u v : Col) (l : Int) : Int :=
  s w fun r => s w fun t => if (t:Int)-r=l then dot (u r) (v t) else 0

def combine (a b : Int) (u v : Int × Int) : Int × Int :=
  (a*u.1+b*v.1,a*u.2+b*v.2)

def expand (w : Nat) (u v : Col) (e f : Row) : Col :=
  fun i => combine (e (i/w)) (f (i/w)) (u (i%w)) (v (i%w))

private theorem expand_at (w i r : Nat) (hr : r<w) (u v : Col) (e f : Row) :
    expand w u v e f (i*w+r)=combine (e i) (f i) (u r) (v r) := by
  have hw : w>0 := by omega
  unfold expand
  rw [Nat.mul_comm i w,Nat.mul_add_div hw,Nat.div_eq_of_lt hr,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

private theorem dot_combine (a b c d : Int) (p q r t : Int × Int) :
    dot (combine a b p q) (combine c d r t) =
    (a*c)*dot p r + (a*d)*dot p t + (b*c)*dot q r + (b*d)*dot q t := by
  simp only [dot,combine,Int.add_mul,Int.mul_add]
  ac_rfl

private theorem cross_block (w : Nat) (l : Int) (a b c d : Int) (u v : Col) :
    (s w fun i => s w fun j => if (j:Int)-i=l then
      dot (combine a b (u i) (v i)) (combine c d (u j) (v j)) else 0) =
    (a*c)*gram w u u l + (a*d)*gram w u v l +
    (b*c)*gram w v u l + (b*d)*gram w v v l := by
  unfold gram
  simp only [←scale_s,←add_s]
  apply congr_s;intro i hi
  apply congr_s;intro j hj
  by_cases h : (j:Int)-i=l <;> simp [h,dot_combine]

/-- One common Laurent norm on the diagonal and zero cross-correlations
at every lag. These are local, finite properties of the two block columns. -/
def unitGram (w : Nat) (C : Int) (u v : Col) := ∀ l : Int,
  gram w u u l=(if l=0 then C else 0) ∧ gram w v v l=(if l=0 then C else 0) ∧
  gram w u v l=0 ∧ gram w v u l=0

theorem block_lag (m w k : Nat) (C : Int) (u v : Col) (e f : Row) (hg : unitGram w C u v) :
    lag (m*w) k (expand w u v e f) =
    C * s m (fun i => s m (fun j =>
       if i*w+k=j*w then e i*e j+f i*f j else 0)) := by
  unfold lag
  rw [blocks_s]
  simp only [←scale_s]
  apply congr_s;intro i hi
  simp only [blocks_s m w]
  rw [commute_s w m]
  apply congr_s;intro j hj
  let l : Int := (i*w+k : Nat) - (j*w : Nat)
  have same :
      (s w fun r => s w fun t => if i*w+r+k=j*w+t then
          dot (expand w u v e f (i*w+r)) (expand w u v e f (j*w+t)) else 0) =
      (s w fun r => s w fun t => if (t:Int)-r=l then
          dot (combine (e i) (f i) (u r) (v r)) (combine (e j) (f j) (u t) (v t)) else 0) := by
    apply congr_s;intro r hr
    apply congr_s;intro t ht
    rw [expand_at w i r hr,expand_at w j t ht]
    by_cases he : i*w+r+k=j*w+t
    · simp [he,show (t:Int)-r=l by dsimp [l];omega]
    · simp [he,show ¬(t:Int)-r=l by dsimp [l];omega]
  rw [same,cross_block]
  obtain ⟨gu,gv,guv,gvu⟩ := hg l
  rw [gu,gv,guv,gvu]
  by_cases h : i*w+k=j*w
  · have hl : l=0 := by dsimp [l];omega
    simp [h,hl,Int.mul_add,Int.mul_comm]
  · have hl : l≠0 := by dsimp [l];omega
    simp [h,hl]

private theorem scaled_lag (m w k : Nat) (hw : 0<w) (e f : Row) :
    (s m fun i => s m fun j => if i*w+k=j*w then e i*e j+f i*f j else 0) =
    if k%w=0 then lag m (k/w) (fun i => (e i,f i)) else 0 := by
  by_cases hk : k%w=0
  · rw [if_pos hk]
    have he : (k/w)*w=k := by
      have h := Nat.div_add_mod k w
      rw [hk,Nat.add_zero,Nat.mul_comm] at h
      exact h
    apply congr_s;intro i hi
    apply congr_s;intro j hj
    change (if i*w+k=j*w then _ else _) = (if i+k/w=j then _ else _)
    by_cases h : i+k/w=j
    · have hm := congrArg (· * w) h
      simp only [Nat.add_mul,he] at hm
      simp [h,hm,dot]
    · have hm : i*w+k≠j*w := by
        intro eq
        rw [←he,←Nat.add_mul] at eq
        exact h (Nat.eq_of_mul_eq_mul_right hw eq)
      simp [h,hm]
  · rw [if_neg hk,←zero_s m]
    apply congr_s;intro i hi
    rw [←zero_s m]
    apply congr_s;intro j hj
    have hm : i*w+k≠j*w := by
      intro he
      have hh := congrArg (· % w) he
      simp [Nat.add_mod,Nat.mul_mod_left] at hh
      exact hk hh
    simp [hm,zero_s]

/-- The exact nonwrapping correlation sum of the expanded binary candidate,
including all cross-block shifts and the central energy at k=0. -/
theorem correlation_substitution (m w k : Nat) (hw : 0<w) (C : Int) (u v : Col)
    (e f : Row) (hg : unitGram w C u v) :
    let out := expand w u v e f
    corr (m*w) k (fun i => (out i).1)+corr (m*w) k (fun i => (out i).2) =
    if k%w=0 then C*(corr m (k/w) e+corr m (k/w) f) else 0 := by
  dsimp only
  rw [←lag_eq_corr,block_lag m w k C u v e f hg,scaled_lag m w k hw e f]
  by_cases hk : k%w=0 <;> simp [hk,lag_eq_corr]

theorem complementary_iff (m w : Nat) (hw : 0<w) (C : Int) (nonzero : C ≠ 0)
    (u v : Col) (e f : Row) (hg : unitGram w C u v) :
    let out := expand w u v e f
    complementary (m*w) (fun i => (out i).1) (fun i => (out i).2) ↔ complementary m e f := by
  constructor
  · intro hc k hk hm
    have eq := hc (k*w) (Nat.mul_pos hk hw) (Nat.mul_lt_mul_of_pos_right hm hw)
    rw [correlation_substitution _ _ _ hw C u v e f hg] at eq
    simpa [Nat.mul_mod_left,Nat.mul_div_cancel _ hw,Int.mul_eq_zero,nonzero] using eq
  · intro hc k hk hm
    rw [correlation_substitution _ _ _ hw C u v e f hg]
    split
    · rename_i hz
      have he := Nat.div_add_mod k w
      rw [hz,Nat.add_zero,Nat.mul_comm] at he
      have hp : 0 < k/w := by
        apply Nat.pos_of_ne_zero
        intro z
        rw [show k/w=0 by omega,Nat.zero_mul] at he
        omega
      have hl : k/w<m := by
        apply (Nat.mul_lt_mul_right hw).mp
        rwa [he]
      rw [hc _ hp hl,Int.mul_zero]
    · rfl

/-- The sixteen root/filter cases in quartic-descent.py, with ternary
columns encoded by a common support mask and two row sign masks
(bit one represents a negative sign; index zero is the low bit). -/
structure Code where
  root : Nat
  filter : List Nat
  selectU : Nat
  rowOne : Nat
  rowTwo : Nat

def codes : List Code := [
  ⟨2, [1, 1, 0, 2, 3], 0xd3, 0x25f, 0x33a⟩,
  ⟨2, [1, 1, 0, 3, 2], 0xd3, 0x26f, 0xf5⟩,
  ⟨2, [1, 2, 0, 1, 3], 0x2f, 0x1f9, 0x1ae⟩,
  ⟨2, [1, 2, 0, 4, 2], 0x2f, 0x251, 0x1f9⟩,
  ⟨2, [1, 3, 0, 1, 2], 0x2f, 0xfb, 0x353⟩,
  ⟨2, [1, 3, 0, 4, 3], 0x2f, 0x353, 0x304⟩,
  ⟨2, [1, 4, 0, 2, 2], 0xd3, 0xc5, 0x25f⟩,
  ⟨2, [1, 4, 0, 3, 3], 0xd3, 0xf5, 0x190⟩,
  ⟨3, [1, 1, 0, 2, 3], 0xd3, 0x25f, 0xc5⟩,
  ⟨3, [1, 1, 0, 3, 2], 0xd3, 0x26f, 0x30a⟩,
  ⟨3, [1, 2, 0, 1, 3], 0x2f, 0x1f9, 0x251⟩,
  ⟨3, [1, 2, 0, 4, 2], 0x2f, 0x251, 0x206⟩,
  ⟨3, [1, 3, 0, 1, 2], 0x2f, 0xfb, 0xac⟩,
  ⟨3, [1, 3, 0, 4, 3], 0x2f, 0x353, 0xfb⟩,
  ⟨3, [1, 4, 0, 2, 2], 0xd3, 0xc5, 0x1a0⟩,
  ⟨3, [1, 4, 0, 3, 3], 0xd3, 0xf5, 0x26f⟩]

def Code.sign (c : Code) (j : Nat) : Int × Int :=
  (if c.rowOne.testBit j then -1 else 1, if c.rowTwo.testBit j then -1 else 1)

def Code.u (c : Code) : Col := fun j => if c.selectU.testBit j then c.sign j else (0,0)
def Code.v (c : Code) : Col := fun j => if c.selectU.testBit j then (0,0) else c.sign j

private def gramCheck (c : Code) := (List.range 19).all fun i =>
  let l : Int := (i:Int)-9
  let d : Int := if l=0 then 10 else 0
  decide (gram 10 c.u c.u l=d ∧ gram 10 c.v c.v l=d ∧
          gram 10 c.u c.v l=0 ∧ gram 10 c.v c.u l=0)

set_option maxHeartbeats 0 in
private theorem gramTable : codes.all gramCheck = true := by decide

private theorem gram_outside (w : Nat) (u v : Col) (l : Int)
    (h : l ≤ -(w:Int) ∨ (w:Int) ≤ l) : gram w u v l = 0 := by
  unfold gram
  calc
    _ = s w (fun _ => 0) := by
      apply congr_s;intro r hr
      calc
        _ = s w (fun _ => 0) := by
          apply congr_s;intro t ht
          simp only [if_neg (show (t:Int)-r≠l by omega)]
        _ = _ := zero_s w
    _ = _ := zero_s w

theorem verified_gram (c : Code) (hc : c ∈ codes) : unitGram 10 10 c.u c.v := by
  intro l
  by_cases inside : -10<l ∧ l<10
  · let j := (l+9).toNat
    have hj : j<19 := by dsimp [j];omega
    have he : (j:Int)-9=l := by dsimp [j];omega
    have valid := List.all_eq_true.mp gramTable c hc
    unfold gramCheck at valid
    have row := List.all_eq_true.mp valid j (List.mem_range.mpr hj)
    simp only [decide_eq_true_eq,he] at row
    exact row
  · have outside : l ≤ -(10:Int) ∨ (10:Int) ≤ l := by omega
    have hn : l≠0 := by omega
    simp [hn,gram_outside 10 _ _ l outside]

/-- Each encoded output position copies one sign of its outer pair,
possibly negated. This statement does not need the Gram calculation. -/
theorem binary_expansion (m : Nat) (c : Code) (e f : Row)
    (he : binary m e) (hf : binary m f) :
    let out := expand 10 c.u c.v e f
    binary (m*10) (fun i => (out i).1) ∧ binary (m*10) (fun i => (out i).2) := by
  have hs (i : Nat) (hi : i<m*10) :
      let out := expand 10 c.u c.v e f i
      (out.1=1 ∨ out.1= -1) ∧ (out.2=1 ∨ out.2= -1) := by
    have hm : i/10<m := by omega
    cases h : c.selectU.testBit (i%10) <;>
      cases h1 : c.rowOne.testBit (i%10) <;> cases h2 : c.rowTwo.testBit (i%10) <;>
      simp [expand,combine,Code.u,Code.v,Code.sign,h,h1,h2] <;>
      have ra := he _ hm <;> have rb := hf _ hm <;> omega
  exact ⟨fun i hi => (hs i hi).1, fun i hi => (hs i hi).2⟩

theorem quartic_iff (m : Nat) (c : Code) (hc : c ∈ codes) (e f : Row) :
    let out := expand 10 c.u c.v e f
    complementary (m*10) (fun i => (out i).1) (fun i => (out i).2) ↔ complementary m e f :=
  complementary_iff m 10 (by decide) 10 (by decide) c.u c.v e f (verified_gram c hc)

/-- A finite binary word over the four column blocks, without supplying
global outer rows in advance. Each local choice records two signs. -/
def blockWord (m : Nat) (c : Code) (x y : Row) := ∀ i, i<m →
  ∃ (p : Int × Int), (p.1=1 ∨ p.1= -1) ∧ (p.2=1 ∨ p.2= -1) ∧
    ∀ r, r<10 → (x (i*10+r), y (i*10+r)) = combine p.1 p.2 (c.u r) (c.v r)

private theorem corr_agree (n k : Nat) (f g : Row) (h : ∀ i, i<n → f i=g i) :
    corr n k f=corr n k g := by
  change s (n-k) _=s (n-k) _
  apply congr_s;intro i hi
  rw [h i (by omega),h (i+k) (by omega)]

/-- For each certified quartic alphabet, the possible lengths of a
complementary block word are exactly ten times the binary Golay lengths. -/
theorem block_word_exists_iff (m : Nat) (c : Code) (hc : c ∈ codes) :
    (∃ x y, binary (m*10) x ∧ binary (m*10) y ∧
       complementary (m*10) x y ∧ blockWord m c x y) ↔
    (∃ e f, binary m e ∧ binary m f ∧ complementary m e f) := by
  constructor
  · rintro ⟨x,y,_,_,comp,blocks⟩
    let pick (i : Nat) : Int × Int :=
      if hi : i<m then Classical.choose (blocks i hi) else (1,1)
    have spec (i : Nat) (hi : i<m) :
        ((pick i).1=1 ∨ (pick i).1= -1) ∧ ((pick i).2=1 ∨ (pick i).2= -1) ∧
          ∀ r, r<10 → (x (i*10+r),y (i*10+r)) =
            combine (pick i).1 (pick i).2 (c.u r) (c.v r) := by
      simpa only [pick,dif_pos hi] using Classical.choose_spec (blocks i hi)
    let e : Row := fun i => (pick i).1
    let f : Row := fun i => (pick i).2
    let out := expand 10 c.u c.v e f
    have same (j : Nat) (hj : j<m*10) : (x j,y j)=out j := by
      have q := (spec (j/10) (by omega)).2.2 (j%10) (by omega)
      have idx : (j/10)*10+j%10=j := by omega
      rw [idx] at q
      exact q
    refine ⟨e,f,fun i hi => (spec i hi).1,fun i hi => (spec i hi).2.1,?_⟩
    apply (quartic_iff m c hc e f).mp
    intro k hk hm
    have a := corr_agree (m*10) k x (fun j => (out j).1)
        (fun j hj => congrArg Prod.fst (same j hj))
    have b := corr_agree (m*10) k y (fun j => (out j).2)
        (fun j hj => congrArg Prod.snd (same j hj))
    change corr _ _ (fun j => (out j).1) + corr _ _ (fun j => (out j).2) = 0
    rw [←a,←b]
    exact comp k hk hm
  · rintro ⟨e,f,he,hf,hcomp⟩
    let out := expand 10 c.u c.v e f
    have hb := binary_expansion m c e f he hf
    refine ⟨fun j => (out j).1,fun j => (out j).2,hb.1,hb.2,
      (quartic_iff m c hc e f).mpr hcomp,?_⟩
    intro i hi
    refine ⟨(e i,f i),he i hi,hf i hi,?_⟩
    intro r hr
    exact expand_at 10 i r hr c.u c.v e f

#print axioms correlation_substitution
#print axioms binary_expansion
#print axioms quartic_iff
#print axioms block_word_exists_iff
end QuarticBlock
