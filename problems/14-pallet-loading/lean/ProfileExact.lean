import ProfileChains
import ProfileContract

/-! A layer criterion for every prescribed split when R=mP or R=mP+1.
Here P horizontal tiles and R vertical tiles fit across the width and
every fitting sum satisfies the triangular bound. The proof allows any
height. -/

namespace PalletLoading.Support.Sampling.Profile
open AxisChange Finset Progression

variable {W H a b P R m k l n q L : ℕ}

/-- The assumptions are purely one-dimensional. -/
structure Triangle (W a b P R m : ℕ) : Prop where
  ha : 0<a
  hb : 0<b
  hp : 0<P
  hm : 0<m
  x : P*b≤W
  y : R*a≤W
  fits : FitsInto W b a (P*R) R P
  rem : R=m*P ∨ R=m*P+1

/-- The q complete vertical layers use qR vertical tiles. The remaining
height is shared among P strips, each with u bands of m vertical tiles
and v single horizontal tiles. The last band may be incomplete. -/
def Layers (H a b P R m k l q : ℕ) : Prop :=
  q*b≤H ∧ q*R≤l ∧ ∃ u v : Fin P → ℕ,
    (∀ p, u p*b+v p*a≤H-q*b) ∧ (∑ p, v p)=k ∧
    l≤q*R+m*(∑ p, u p) ∧ q*R+m*(∑ p, u p)<l+m

theorem Triangle.necessary (d : Triangle W a b P R m) (pack : RealSplit W H a b k l) :
    ∃ q, (R=m*P → q=0) ∧ Layers H a b P R m k l q := by
  obtain ⟨C,D,y,h,v,f⟩ := projection pack d.fits
  rcases d.rem with e|e
  · obtain ⟨u,w,fit,total,lo,hi⟩ := f.profiles d.ha d.hb d.hm d.hp (Or.inl e)
    refine ⟨0,fun _ => rfl,by simp,by simp,u,w,?_,total.trans h,?_,?_⟩
    · simpa using fit
    · simpa [v] using lo
    · simpa [v] using hi
  · have hr : 0<R := by omega
    obtain ⟨q,T,x,room,sum,g,thin⟩ := f.peel d.ha d.hb d.hp hr
    obtain ⟨u,w,fit,total,lo,hi⟩ := g.profiles d.ha d.hb d.hm d.hp (Or.inr ⟨e,thin⟩)
    exact ⟨q,by omega,room,by omega,u,w,fit,total.trans h,by omega,by omega⟩

private theorem sum_mask {n : ℕ} (o : Fin n → Bool) (t : Bool) :
    (univ.filter (fun i => o i=t)).card=count o t := by
  unfold count
  rw [← sum_filter]
  simp

/-- Delete excess vertical tiles without affecting the horizontal count. -/
theorem trim (p : RealSplit W H a b k L) (le : l≤L) : RealSplit W H a b k l := by
  classical
  obtain ⟨o,ck,cv,x,y,f,s⟩ := real_split_iff.mp p
  let C := univ.filter (fun i => o i=false)
  let D := univ.filter (fun i => o i=true)
  have card : C.card=k := (sum_mask o false).trans ck
  have vd : D.card=L := (sum_mask o true).trans cv
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (le.trans_eq vd.symm)
  have dis : Disjoint C T := by
    rw [disjoint_left]
    intro i hi ht
    exact Bool.false_ne_true ((mem_filter.mp hi).2.symm.trans (mem_filter.mp (sub ht)).2)
  let U := C ∪ T
  have size : Fintype.card U=k+l := by
    simp only [Fintype.card_coe,U,card_union_of_disjoint dis,card,ct]
  let e := (Fintype.equivFinOfCardEq size).symm
  let r (i : Fin (k+l)) := (e i).val
  have inj : Function.Injective r := fun _ _ h => e.injective (Subtype.ext h)
  apply real_split_iff.mpr
  have first : count (o ∘ r) false=k := by
    have test : U.filter (fun i => o i=false)=C := by
      ext i
      simp only [U,C,mem_filter,mem_union,mem_univ,true_and]
      tauto
    calc
      _ = ∑ i : U, if o i.val=false then (1:ℕ) else 0 :=
        e.sum_comp (fun i : U => if o i.val=false then (1:ℕ) else 0)
      _ = ∑ i ∈ U, if o i=false then (1:ℕ) else 0 :=
        Finset.sum_coe_sort U (fun i => if o i=false then (1:ℕ) else 0)
      _ = _ := by rw [← sum_filter,test,sum_const,smul_eq_mul,mul_one,card]
  have second := split (o ∘ r)
  refine ⟨o ∘ r,first,by omega,x ∘ r,y ∘ r,fun i => f (r i),?_⟩
  exact fun i j ne => s (r i) (r j) (fun h => ne (inj h))

private theorem strip {i j : ℕ} (f : i*b+j*a≤H) :
    GridPlan a b (max b (m*a)) H 2 j (m*i) := by
  have x : GridPlan a b (max b (m*a)) (j*a) 1 j 0 := by
    have h : GridPlan a b (1*b) (j*a) 1 (1*j) 0 := GridPlan.grid false 1 j
    rw [one_mul,one_mul] at h
    exact h.pad (le_max_left _ _) le_rfl
  have y : GridPlan a b (max b (m*a)) (i*b) 1 0 (m*i) :=
    (GridPlan.grid (a:=a) (b:=b) true m i).pad (le_max_right _ _) le_rfl
  rw [add_comm] at f
  simpa only [add_zero,zero_add] using (x.above y).pad le_rfl f

private theorem combine (u v : Fin P → ℕ) (f : ∀ i, u i*b+v i*a≤H) (S : Finset (Fin P)) :
    ∃ c, GridPlan a b (S.card*max b (m*a)) H c (∑ i ∈ S, v i) (m*∑ i ∈ S, u i) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : GridPlan a b 0 0 1 0 0 := by
      simpa [size] using GridPlan.grid (a:=a) (b:=b) false 0 0
    exact ⟨1,by simpa using h.pad le_rfl (Nat.zero_le H)⟩
  | @insert i S ne ih =>
    obtain ⟨c,p⟩ := ih
    have q := p.beside (strip (m:=m) (f i))
    rw [card_insert_of_not_mem ne,add_mul,one_mul,sum_insert ne,sum_insert ne,
      add_comm (v i),add_comm (u i),mul_add]
    exact ⟨_,q⟩

/-- From profiles to an actual real packing, allowing the last group
to be short by fewer than m tiles. -/
theorem Triangle.realize_many (d : Triangle W a b P R m) (room : q*b≤H)
    (u v : Fin P → ℕ) (fit : ∀ i, u i*b+v i*a≤H-q*b) (tot : (∑ i, v i)=k)
    (enough : l≤q*R+m*(∑ i, u i)) : RealSplit W H a b k l := by
  obtain ⟨c,p⟩ := combine (m:=m) u v fit univ
  rw [card_univ,Fintype.card_fin,tot] at p
  have wide : P*max b (m*a) ≤ W := by
    rcases le_total b (m*a) with h|h
    · rw [max_eq_right h,← mul_assoc,mul_comm P m]
      have le : m*P≤R := by have := d.rem; omega
      exact (Nat.mul_le_mul_right a le).trans d.y
    · rw [max_eq_left h]
      exact d.x
  have layer : GridPlan a b W (q*b) 1 0 (R*q) :=
    (GridPlan.grid (a:=a) (b:=b) true R q).pad d.y le_rfl
  have combined := layer.above (p.pad wide le_rfl)
  rw [Nat.add_sub_of_le room,zero_add,mul_comm R q] at combined
  exact trim combined.sound enough

theorem Triangle.realize (d : Triangle W a b P R m) (g : Layers H a b P R m k l q) :
    RealSplit W H a b k l := by
  obtain ⟨room,_,u,v,fit,tot,enough,_⟩ := g
  exact d.realize_many room u v fit tot enough

/-- For R=mP there is no need to remove any vertical layer. For
R=mP+1 the number of layers is existentially quantified. -/
theorem Triangle.exact (d : Triangle W a b P R m) :
    RealSplit W H a b k l ↔ ∃ q, (R=m*P → q=0) ∧ Layers H a b P R m k l q :=
  ⟨d.necessary,fun ⟨_,_,g⟩ => d.realize g⟩

#print axioms Triangle.necessary
#print axioms trim
#print axioms Triangle.realize_many
#print axioms Triangle.realize
#print axioms Triangle.exact
end PalletLoading.Support.Sampling.Profile
