import QuaternaryShiftGram
import Mathlib.Data.Fintype.Pi

namespace QuaternaryBlockSigns
open scoped BigOperators
open QuaternaryShiftGram

def sign (b : Bool) : ℤ := if b then -1 else 1

private def flip {ι : Type} [DecidableEq ι] (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun e j := if j=i then !(e j) else e j
  invFun e j := if j=i then !(e j) else e j
  left_inv e := by funext j; by_cases h : j=i <;> simp [h]
  right_inv e := by funext j; by_cases h : j=i <;> simp [h]

/-- The entire common sign sample on a finite family of blocks, counted
with multiplicity. Flipping one bit pairs opposite unequal-block products. -/
theorem orthogonal_signs {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ e : ι → Bool, sign (e i)*sign (e j)) =
      if i=j then (Fintype.card (ι → Bool):ℤ) else 0 := by
  by_cases h : i=j
  · subst j
    have sq (b : Bool) : sign b*sign b=1 := by cases b <;> decide
    simp [sq]
  · rw [if_neg h]
    let g : (ι → Bool) → ℤ := fun e => sign (e i)*sign (e j)
    have neg (e : ι → Bool) : g (flip i e) = -g e := by
      dsimp [g,flip]
      simp only [if_pos rfl,if_neg (Ne.symm h)]
      cases e i <;> cases e j <;> decide
    have rel := (flip i).sum_comp g
    simp_rw [neg] at rel
    rw [Finset.sum_neg_distrib] at rel
    change (∑ e, g e)=0
    omega

def tilde (n : ℕ) (blocks : Finset ℤ) (e : blocks → Bool)
    (x : ℤ → ℤ) (k : ℤ) : ℤ :=
  (if h : k/(n:ℤ)∈blocks then sign (e ⟨k/n,h⟩) else 1) * x (k%n)

theorem full_product (n : ℕ) (blocks : Finset ℤ) (x y : ℤ → ℤ) (a b : ℤ)
    (ha : a/(n:ℤ)∈blocks) (hb : b/(n:ℤ)∈blocks) :
    4 * (∑ e : blocks → Bool, tilde n blocks e x a * tilde n blocks e y b) =
      (Fintype.card (blocks → Bool):ℤ)*productAt n x y a b := by
  let u : blocks := ⟨a/n,ha⟩
  let v : blocks := ⟨b/n,hb⟩
  have each (e : blocks → Bool) : tilde n blocks e x a * tilde n blocks e y b =
      (sign (e u)*sign (e v))*(x (a%n)*y (b%n)) := by
    simp only [tilde,dif_pos ha,dif_pos hb,u,v]; ring
  simp_rw [each]
  rw [←Finset.sum_mul,orthogonal_signs,sign_average]
  by_cases h : a/(n:ℤ)=b/n
  · rw [if_pos h,if_pos (Subtype.ext h : u=v)]; ring
  · rw [if_neg h,if_neg (fun eq : u=v => h (congrArg Subtype.val eq))]; ring

/-- The literal rows from every assignment of common signs to all relevant
blocks give the ordinary zero-padded correlation with the uniform multiplicity. -/
theorem full_shifted (n : ℕ) [NeZero n] (blocks : Finset ℤ) (x y : ℤ → ℤ) (r s : ℤ)
    (cover : ∀ k : ZMod n, ((k.val:ℤ)-r)/n∈blocks ∧ ((k.val:ℤ)-s)/n∈blocks) :
    (∑ e : blocks → Bool, ∑ k : ZMod n,
      tilde n blocks e x (k.val-r)*tilde n blocks e y (k.val-s)) =
      (Fintype.card (blocks → Bool):ℤ)*lag n x y (r-s) := by
  rw [Finset.sum_comm]
  have scaled : 4*(∑ k : ZMod n, ∑ e : blocks → Bool,
      tilde n blocks e x (k.val-r)*tilde n blocks e y (k.val-s)) =
      (Fintype.card (blocks → Bool):ℤ)*shifted n x y r s := by
    unfold shifted
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact full_product _ _ _ _ _ _ (cover k).1 (cover k).2
  rw [shifted_eq_lag,mul_left_comm] at scaled
  omega

def blocksFor (n : ℕ) [NeZero n] (offsets : Finset ℤ) : Finset ℤ :=
  Finset.univ.biUnion fun k : ZMod n => offsets.image fun r => ((k.val:ℤ)-r)/n

private theorem in_blocks (n : ℕ) [NeZero n] (offsets : Finset ℤ) (r : ℤ) (hr : r∈offsets)
    (k : ZMod n) : ((k.val:ℤ)-r)/n∈blocksFor n offsets := by
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩

def column (n : ℕ) [NeZero n] (offsets : Finset ℤ) (a b : Golay.Row)
    (e : blocksFor n offsets → Bool) (k : ZMod n) (d j : ℤ) : ℤ × ℤ :=
  (tilde n _ e (extend a) (k.val-(d-j)), -tilde n _ e (extend b) (k.val-j))

/-- Real and imaginary coordinates of the ordinary Hermitian product of two
complex columns, summed over all common block-sign assignments and positions. -/
def columnGram (n : ℕ) [NeZero n] (offsets : Finset ℤ) (a b : Golay.Row) (d j l : ℤ) : ℤ × ℤ :=
  let c := fun e k t => column n offsets a b e k d t
  (∑ e, ∑ k, ((c e k j).1*(c e k l).1+(c e k j).2*(c e k l).2),
   ∑ e, ∑ k, ((c e k j).1*(c e k l).2-(c e k j).2*(c e k l).1))

theorem finite_gram (n : ℕ) [NeZero n] (offsets : Finset ℤ) (a b : Golay.Row)
    (ha : Golay.binary n a) (hb : Golay.binary n b) (hc : Golay.complementary n a b)
    (d j l : ℤ) (haj : d-j∈offsets) (hbj : j∈offsets) (hal : d-l∈offsets) (hbl : l∈offsets) :
    columnGram n offsets a b d j l =
      if j=l then (2*(n:ℤ)*Fintype.card (blocksFor n offsets → Bool),0) else (0,0) := by
  let B:=blocksFor n offsets
  let N : ℤ:=Fintype.card (B → Bool)
  have product (x y : ℤ → ℤ) (r s : ℤ) (hr : r∈offsets) (hs : s∈offsets) :
      (∑ e : B → Bool, ∑ k : ZMod n, tilde n B e x (k.val-r)*tilde n B e y (k.val-s)) =
        N*lag n x y (r-s) :=
    full_shifted _ _ _ _ _ _ (fun k => ⟨in_blocks _ _ r hr k,in_blocks _ _ s hs k⟩)
  have id:=binary_gram n a b ha hb hc d j l
  unfold gram at id
  simp only [shifted_eq_lag] at id
  unfold columnGram column
  simp only [neg_mul_neg,mul_neg,neg_mul,neg_neg,sub_neg_eq_add,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [product _ _ _ _ haj hal,product _ _ _ _ hbj hbl, product _ _ _ _ haj hbl,product _ _ _ _ hbj hal]
  by_cases eq : j=l
  · rw [if_pos eq] at id ⊢
    have re := congrArg Prod.fst id
    have im := congrArg Prod.snd id
    dsimp only at re im
    have r : lag n (extend a) (extend a) (d-j-(d-l)) + lag n (extend b) (extend b) (j-l) = 2*n := by omega
    have t : lag n (extend b) (extend a) (j-(d-l)) = lag n (extend a) (extend b) (d-j-l) := by omega
    rw [←mul_add,r,t]
    dsimp [N,B]; congr 1 <;> ring
  · rw [if_neg eq] at id ⊢
    have re := congrArg Prod.fst id
    have im := congrArg Prod.snd id
    dsimp only at re im
    have r : lag n (extend a) (extend a) (d-j-(d-l)) + lag n (extend b) (extend b) (j-l) = 0 := by omega
    have t : lag n (extend b) (extend a) (j-(d-l)) = lag n (extend a) (extend b) (d-j-l) := by omega
    rw [←mul_add,r,t]; simp

/-- Division by 1+i on pairs of odd integer coordinates. -/
def phase (u : ℤ × ℤ) : ℤ × ℤ := ((u.1+u.2)/2,(u.2-u.1)/2)

abbrev isUnitPhase (u : ℤ × ℤ) : Prop := u=(1,0) ∨ u=(-1,0) ∨ u=(0,1) ∨ u=(0,-1)

private abbrev isSign (u : ℤ) := u=1 ∨ u= -1

private theorem tilde_sign (n : ℕ) [NeZero n] (B : Finset ℤ) (e : B → Bool)
    (x : Golay.Row) (hx : Golay.binary n x) (k : ℤ) : isSign (tilde n B e (extend x) k) := by
  have hn : 0<(n:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have lo:=Int.emod_nonneg k (Ne.symm (ne_of_lt hn))
  have hi:=Int.emod_lt_of_pos k hn
  have h:=hx (k%(n:ℤ)).toNat (by omega)
  unfold tilde extend
  have productSign (a b : ℤ) (ha : isSign a) (hb : isSign b) : isSign (a*b) := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide
  apply productSign _ _ _ h
  split
  · rename_i q
    cases e ⟨k/n,q⟩ <;> decide
  · left; rfl

private theorem colSigns (n : ℕ) [NeZero n] (s : Finset ℤ) (a b : Golay.Row)
    (ha : Golay.binary n a) (hb : Golay.binary n b) (e : blocksFor n s → Bool)
    (k : ZMod n) (d j : ℤ) :
    isSign (column n s a b e k d j).1 ∧ isSign (column n s a b e k d j).2 := by
  constructor
  · exact tilde_sign n _ e a ha _
  · have hy:=tilde_sign n (blocksFor n s) e b hb ((k.val:ℤ)-j)
    change isSign (-tilde n _ e (extend b) (k.val-j))
    rcases hy with h|h <;> rw [h] <;> decide

theorem normalized_entries (n : ℕ) [NeZero n] (s : Finset ℤ) (a b : Golay.Row)
    (ha : Golay.binary n a) (hb : Golay.binary n b) (e : blocksFor n s → Bool)
    (k : ZMod n) (d j : ℤ) : isUnitPhase (phase (column n s a b e k d j)) := by
  obtain ⟨hx,hy⟩:=colSigns n s a b ha hb e k d j
  unfold phase
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] <;> decide

def herm (a b : ℤ × ℤ) : ℤ × ℤ := (a.1*b.1+a.2*b.2,a.1*b.2-a.2*b.1)

private theorem doublePhase (a b : ℤ × ℤ) (ax : isSign a.1) (ay : isSign a.2)
    (bx : isSign b.1) (byy : isSign b.2) :
    2*(herm (phase a) (phase b)).1=(herm a b).1 ∧
    2*(herm (phase a) (phase b)).2=(herm a b).2 := by
  unfold herm phase
  rcases ax with h|h <;> rcases ay with g|g <;> rcases bx with f|f <;> rcases byy with t|t <;>
    simp only [h,g,f,t] <;> decide

def normalizedGram (n : ℕ) [NeZero n] (s : Finset ℤ) (a b : Golay.Row) (d j l : ℤ) : ℤ × ℤ :=
  let h := fun e k => herm (phase (column n s a b e k d j)) (phase (column n s a b e k d l))
  (∑ e, ∑ k, (h e k).1, ∑ e, ∑ k, (h e k).2)

theorem normalized_gram (n : ℕ) [NeZero n] (s : Finset ℤ) (a b : Golay.Row)
    (ha : Golay.binary n a) (hb : Golay.binary n b) (hc : Golay.complementary n a b)
    (d j l : ℤ) (haj : d-j∈s) (hbj : j∈s) (hal : d-l∈s) (hbl : l∈s) :
    normalizedGram n s a b d j l =
      if j=l then ((n:ℤ)*Fintype.card (blocksFor n s → Bool),0) else (0,0) := by
  have twice (e k) := doublePhase _ _ (colSigns n s a b ha hb e k d j).1
    (colSigns n s a b ha hb e k d j).2 (colSigns n s a b ha hb e k d l).1 (colSigns n s a b ha hb e k d l).2
  let G:=normalizedGram n s a b d j l
  have re : 2*G.1=(columnGram n s a b d j l).1 := by
    change 2*(∑ e, ∑ k, _)=(∑ e, ∑ k, _)
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => (twice e k).1
  have im : 2*G.2=(columnGram n s a b d j l).2 := by
    change 2*(∑ e, ∑ k, _)=(∑ e, ∑ k, _)
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => (twice e k).2
  rw [finite_gram n s a b ha hb hc _ _ _ haj hbj hal hbl] at re im
  change G=_
  by_cases h : j=l
  · rw [if_pos h] at re im ⊢
    dsimp only at re im
    rw [mul_assoc] at re
    apply Prod.ext <;> dsimp only <;> omega
  · rw [if_neg h] at re im ⊢
    dsimp only at re im
    apply Prod.ext <;> dsimp only <;> omega

#print axioms normalized_entries
#print axioms normalized_gram
#print axioms finite_gram
#print axioms orthogonal_signs
#print axioms full_product
#print axioms full_shifted
end QuaternaryBlockSigns
