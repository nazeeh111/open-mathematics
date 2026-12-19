import PhaseCounts

/-! If the two bar bounds of three have transverse strict minimizers,
the middle vacancy lies between two full columns. -/
namespace PalletLoading.Phases
open Lines Finset

variable {u v W H n x l r : ℕ} {Z : Fin n → Box} {neg : Bool}
variable {S : Finset (ℕ × ℕ)}

def Pattern (u v W H : ℕ) (neg : Bool) : Prop :=
  W%u = (if neg then 1 else u-1) ∧ H%u = (if neg then 3 else u-3) ∧
  W%v = (if neg then v-3 else 3) ∧ H%v = (if neg then v-1 else 1)

structure Triple (S : Finset (ℕ × ℕ)) (u v W : ℕ) (neg : Bool) (l x r : ℕ) : Prop where
  sites : ∃ y z t, S={(l,y),(x+1,z),(r,t)}
  left : l<x
  right : x+2<r
  inside : x+2<W
  posL : l%u = if neg then 0 else u-1
  posM : (x+1)%u = if neg then 0 else u-1
  side : if neg then v-3≤l%v else l%v<3
  diff : l%v≠(x+1)%v

private theorem high (g : Good Z W H u v) {m : ℕ} (hm : m=u ∨ m=v) (mp : 0<m)
    (eq : (missing Z W H).card=3) (sz : W%m*(H%m)=3)
    (gt : 3<(m-W%m)*(m-H%m)) :
    shadow m (missing Z W H)=upperBlock W H m := by
  have le : (shadow m (missing Z W H)).card≤3 := le_trans card_image_le eq.le
  rcases g.blocks hm mp with p|p
  · apply Eq.symm
    refine eq_of_subset_of_card_le p ?_
    rw [upperBlock,card_product,axis_card,axis_card,sz]
    exact le
  · have := le_trans (card_le_card p) le
    rw [lowerBlock,card_product,axis_card,axis_card] at this
    omega

private theorem low (g : Good Z W H u v) {m : ℕ} (hm : m=u ∨ m=v) (mp : 0<m)
    (eq : (missing Z W H).card=3) (sz : (m-W%m)*(m-H%m)=3)
    (gt : 3<W%m*(H%m)) :
    shadow m (missing Z W H)=lowerBlock W H m := by
  have le : (shadow m (missing Z W H)).card≤3 := le_trans card_image_le eq.le
  rcases g.blocks hm mp with p|p
  · have := le_trans (card_le_card p) le
    rw [upperBlock,card_product,axis_card,axis_card] at this
    omega
  · apply Eq.symm
    refine eq_of_subset_of_card_le p ?_
    rw [lowerBlock,card_product,axis_card,axis_card,sz]
    exact le

private theorem shapes (g : Good Z W H u v) (hu : 5≤u) (hv : 5≤v)
    (eq : (missing Z W H).card=3) (p : Pattern u v W H neg) :
    (shadow v (missing Z W H)).card=3 ∧
    ∀ z ∈ missing Z W H, z.1%u=(if neg then 0 else u-1) ∧
      z.2%v=(if neg then v-1 else 0) ∧ (if neg then v-3≤z.1%v else z.1%v<3) := by
  have hit (m : ℕ) (z : ℕ × ℕ) (hz : z ∈ missing Z W H) :
      (z.1%m,z.2%m) ∈ shadow m (missing Z W H) := mem_image.mpr ⟨z,hz,rfl⟩
  cases neg <;> simp only [Pattern,Bool.false_eq_true,if_true,if_false] at p ⊢
  · obtain ⟨wu,hhu,wv,hhv⟩ := p
    have a := low g (.inl rfl) (by omega) eq (by
      rw [show u-W%u=1 by omega,show u-H%u=3 by omega,one_mul]) (by
      have := Nat.mul_le_mul (by omega : 4≤W%u) (by omega : 2≤H%u)
      omega)
    have b := high g (.inr rfl) (by omega) eq (by rw [wv,hhv,mul_one]) (by
      have := Nat.mul_le_mul (by omega : 2≤v-W%v) (by omega : 4≤v-H%v)
      omega)
    constructor
    · rw [b,upperBlock,card_product,axis_card,axis_card,wv,hhv,mul_one]
    intro z hz
    have e := hit u z hz
    have f := hit v z hz
    rw [a,lowerBlock,mem_product,axis_mem,axis_mem] at e
    rw [b,upperBlock,mem_product,axis_mem,axis_mem] at f
    omega
  · obtain ⟨wu,hhu,wv,hhv⟩ := p
    have a := high g (.inl rfl) (by omega) eq (by rw [wu,hhu,one_mul]) (by
      have := Nat.mul_le_mul (by omega : 4≤u-W%u) (by omega : 2≤u-H%u)
      omega)
    have b := low g (.inr rfl) (by omega) eq (by
      rw [show v-W%v=3 by omega,show v-H%v=1 by omega,mul_one]) (by
      have := Nat.mul_le_mul (by omega : 2≤W%v) (by omega : 4≤H%v)
      omega)
    constructor
    · rw [b,lowerBlock,card_product,axis_card,axis_card,
        show v-W%v=3 by omega,show v-H%v=1 by omega,mul_one]
    intro z hz
    have e := hit u z hz
    have f := hit v z hz
    rw [a,upperBlock,mem_product,axis_mem,axis_mem] at e
    rw [b,lowerBlock,mem_product,axis_mem,axis_mem] at f
    omega

private theorem sorted_three (eq : S.card=3)
    (d : ∀ i ∈ S, ∀ j ∈ S, i≠j → i.1≠j.1) :
    ∃ i j k, S={i,j,k} ∧ i.1<j.1 ∧ j.1<k.1 := by
  obtain ⟨i,j,k,ij,ik,jk,e⟩ := card_eq_three.mp eq
  have ii : i∈S := by simp [e]
  have jj : j∈S := by simp [e]
  have kk : k∈S := by simp [e]
  have a := d i ii j jj ij
  have b := d i ii k kk ik
  have c := d j jj k kk jk
  have ord : (i.1<j.1 ∧ j.1<k.1) ∨ (i.1<k.1 ∧ k.1<j.1) ∨
      (j.1<i.1 ∧ i.1<k.1) ∨ (j.1<k.1 ∧ k.1<i.1) ∨
      (k.1<i.1 ∧ i.1<j.1) ∨ (k.1<j.1 ∧ j.1<i.1) := by omega
  rw [e]
  rcases ord with q|q|q|q|q|q
  · exact ⟨i,j,k,rfl,q⟩
  · exact ⟨i,k,j,by ext; simp [or_assoc,or_comm,or_left_comm],q⟩
  · exact ⟨j,i,k,by ext; simp [or_assoc,or_comm,or_left_comm],q⟩
  · exact ⟨j,k,i,by ext; simp [or_assoc,or_comm,or_left_comm],q⟩
  · exact ⟨k,i,j,by ext; simp [or_assoc,or_comm,or_left_comm],q⟩
  · exact ⟨k,j,i,by ext; simp [or_assoc,or_comm,or_left_comm],q⟩

theorem middle (g : Good Z W H u v) (hu : 5≤u) (hv : 5≤v)
    (eq : (missing Z W H).card=3) (p : Pattern u v W H neg) :
    ∃ l x r, Triple (missing Z W H) u v W neg l x r := by
  obtain ⟨sz,loc⟩ := shapes g hu hv eq p
  have inj : Set.InjOn (fun z : ℕ × ℕ => (z.1%v,z.2%v)) (missing Z W H) :=
    card_image_iff.mp (sz.trans eq.symm)
  have dj : ∀ i ∈ missing Z W H, ∀ j ∈ missing Z W H, i≠j → i.1%v≠j.1%v := by
    intro i hi j hj ne e
    exact ne (inj hi hj (Prod.ext e
      ((loc i hi).2.1.trans (loc j hj).2.1.symm)))
  obtain ⟨⟨i,t⟩,⟨j,y⟩,⟨k,z⟩,em,a,b⟩ :=
    sorted_three eq (fun i hi j hj ne h => dj i hi j hj ne (congrArg (·%v) h))
  dsimp only at a b
  have hi : (i,t)∈missing Z W H := by simp [em]
  have hj : (j,y)∈missing Z W H := by simp [em]
  have hk : (k,z)∈missing Z W H := by simp [em]
  obtain ⟨fi,_,ci⟩ := loc _ hi
  have fj := (loc _ hj).1
  have fk := (loc _ hk).1
  have hd := dj _ hi _ hj (by simp;omega)
  have kw := axis_mem.mp (mem_product.mp (mem_sdiff.mp hk).1).1
  change _ ∧ k<0+W at kw
  dsimp only at fi ci fj fk hd
  have l1 := Nat.ModEq.add_le_of_lt (show i ≡ j [MOD u] from fi.trans fj.symm) a
  have l2 := Nat.ModEq.add_le_of_lt (show j ≡ k [MOD u] from fj.trans fk.symm) b
  refine ⟨i,j-1,k,⟨?_,by omega,by omega,by omega,fi,?_,ci,?_⟩⟩
  · exact ⟨t,y,z,by rw [Nat.sub_add_cancel (by omega : 1≤j)];exact em⟩
  · rw [Nat.sub_add_cancel (by omega : 1≤j)]
    exact fj
  · rw [Nat.sub_add_cancel (by omega : 1≤j)]
    exact hd

#print axioms middle
end PalletLoading.Phases

/-! The two incidences at the middle vacancy. Only one vertical phase
is needed, even though there can be many rows of each orientation. -/
namespace PalletLoading.Phases
open Lines Finset
variable {u v W H n x l r i j : ℕ} {Z : Fin n → Box} {neg : Bool}
variable {S : Finset (ℕ × ℕ)}

theorem Triple.total (c : Triple S u v W neg l x r) (f : ℕ → ℕ) :
    ∑ z∈S, f z.1 = f l+(f (x+1)+f r) := by
  obtain ⟨y,z,t,e⟩ := c.sites
  have a := c.left
  have b := c.right
  rw [e,sum_insert (by simp;omega),sum_insert (by simp;omega),sum_singleton]

theorem Triple.missing (c : Triple S u v W neg l x r) :
    holes S x=0 ∧ holes S (x+1)=1 ∧ holes S (x+2)=0 := by
  have a := c.left
  have b := c.right
  have eq (h : ℕ) : holes S h = (if l=h then 1 else 0) +
      ((if x+1=h then 1 else 0)+(if r=h then 1 else 0)) :=
    c.total (fun z => if z=h then 1 else 0)
  rw [eq,eq,eq]
  split_ifs <;> omega

theorem increment {m x : ℕ} (hm : 1<m) :
    (x+1)%m ≠ x%m := by
  intro h
  have := Nat.ModEq.add_le_of_lt (show x ≡ x+1 [MOD m] from h.symm)
    (by omega)
  omega

theorem Triple.zones (c : Triple S u v W neg l x r) (hu : 5≤u) :
    enters S x u 0=(if neg then 1 else 0) ∧
    exits S x u 0=(if neg then 0 else 1) ∧
    enters S (x+2) u 0=(if neg then 2 else 0) ∧
    exits S (x+2) u 0=(if neg then 0 else 2) := by
  have at0 (k : ℕ) (p : k%u = if neg then 0 else u-1) :
      atPhase u 0 k = (if neg then 1 else 0) ∧
      atPhase u 0 (k+1) = (if neg then 0 else 1) := by
    have e : (k+1)%u=(k%u+1)%u := by
      rw [Nat.add_mod k 1, Nat.mod_eq_of_lt (show 1<u by omega)]
    cases neg <;> simp only [Bool.false_eq_true,if_false,if_true] at p ⊢
    · simp only [atPhase,e,p,show u-1+1=u by omega,Nat.mod_self]
      split_ifs <;> omega
    · simp [atPhase,e,p,Nat.mod_eq_of_lt (show 1<u by omega)]
  have a := c.left
  have b := c.right
  obtain ⟨p,q⟩ := at0 l c.posL
  obtain ⟨s,t⟩ := at0 (x+1) c.posM
  have ein (h : ℕ) := c.total (fun z => if z≤h then atPhase u 0 z else 0)
  have eout (h : ℕ) := c.total (fun z => if z<h then atPhase u 0 (z+1) else 0)
  unfold enters exits
  rw [ein,eout,ein,eout]
  simp only [if_pos a.le,if_pos a,if_neg (show ¬x+1≤x by omega),
    if_neg (show ¬x+1<x by omega),if_neg (show ¬r≤x by omega),if_neg (show ¬r<x by omega),
    if_pos (show l≤x+2 by omega),if_pos (show l<x+2 by omega),
    if_pos (show x+1≤x+2 by omega),if_pos (show x+1<x+2 by omega),
    if_neg (show ¬r≤x+2 by omega),if_neg (show ¬r<x+2 by omega),p,q,s,t]
  cases neg <;> decide

theorem Triple.horiz (c : Triple S u v W neg l x r) (hv : 5≤v) :
    ∃ j, atPhase v j 0=0 ∧
      enters S x v j=(if neg then 1 else 0) ∧ exits S x v j=(if neg then 0 else 1) ∧
      (if neg then j≠(x+1)%v else j≠(x+2)%v) := by
  have a := c.left
  have b := c.right
  have s := c.side
  have d := c.diff
  have ein (j : ℕ) := c.total (fun z => if z≤x then atPhase v j z else 0)
  have eout (j : ℕ) := c.total (fun z => if z<x then atPhase v j (z+1) else 0)
  unfold enters exits
  simp only [ein,eout,if_pos a.le,if_pos a,if_neg (show ¬x+1≤x by omega),
    if_neg (show ¬x+1<x by omega),if_neg (show ¬r≤x by omega),if_neg (show ¬r<x by omega),
    add_zero]
  have e := increment (x:=l) (m:=v) (by omega)
  cases neg <;> simp only [Bool.false_eq_true,if_false,if_true] at s ⊢
  · have e1 : (l+1)%v=l%v+1 := by
      rw [Nat.add_mod l 1,Nat.mod_eq_of_lt (by omega : 1<v),
        Nat.mod_eq_of_lt (by omega : l%v+1<v)]
    have e2 : (l+1)%v ≠ (x+2)%v := by
      intro h
      apply d
      exact Nat.ModEq.add_right_cancel' 1 (show l+1 ≡ (x+1)+1 [MOD v] from h)
    exact ⟨(l+1)%v,by simp [atPhase,e1],by simp [atPhase,Ne.symm e],
      by simp [atPhase],e2⟩
  · exact ⟨l%v,by simp [atPhase,show 0≠l%v by omega],by simp [atPhase],
      by simp [atPhase,e],d⟩

#print axioms Triple.zones
#print axioms Triple.horiz
end PalletLoading.Phases
