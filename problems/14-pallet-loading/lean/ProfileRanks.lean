import ProfileTimeline

/-! Keep every m-th vertical interval, beginning with the first in
start order. The active intervals of that length have consecutive
ranks. At every level the horizontal intervals and the selected
vertical ones therefore need at most P slots altogether. -/

namespace PalletLoading.Support.Sampling.Profile
open Finset Lines

variable {ι : Type} [LinearOrder ι] {S C D : Finset ι} {y : ι → ℕ}
  {i j k : ι} {a b d m t P R H : ℕ}

private abbrev Earlier (y : ι → ℕ) (i j : ι) : Prop :=
  y i<y j ∨ y i=y j ∧ i<j

private def prior (S : Finset ι) (y : ι → ℕ) (i : ι) := S.filter (fun j => Earlier y j i)
private def rank (S : Finset ι) (y : ι → ℕ) (i : ι) := (prior S y i).card

private theorem self (S : Finset ι) (y : ι → ℕ) (i : ι) : i ∉ prior S y i := by
  simp [prior,Earlier]

private theorem before (hi : i ∈ S) (h : Earlier y i j) :
    rank S y i < rank S y j := by
  apply card_lt_card
  refine ⟨?_,fun sub => self S y i (sub (mem_filter.mpr ⟨hi,h⟩))⟩
  intro k g
  obtain ⟨mem,e⟩ := mem_filter.mp g
  apply mem_filter.mpr
  refine ⟨mem,?_⟩
  rcases e with e|⟨eq,lt⟩
  · exact Or.inl (e.trans_le (h.elim le_of_lt (fun g => g.1.le)))
  · rcases h with h|⟨u,v⟩
    · exact Or.inl (eq.trans_lt h)
    · exact Or.inr ⟨eq.trans u,lt.trans v⟩

private theorem rank_inj (S : Finset ι) (y : ι → ℕ) :
    Set.InjOn (rank S y) S := by
  intro i hi j hj e
  rcases lt_trichotomy (y i) (y j) with lt|eq|gt
  · exact False.elim ((before hi (Or.inl lt)).ne e)
  · rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((before hi (Or.inr ⟨eq,lt⟩)).ne e)
    · rfl
    · exact False.elim ((before hj (Or.inr ⟨eq.symm,gt⟩)).ne e.symm)
  · exact False.elim ((before hj (Or.inl gt)).ne e.symm)

private theorem rank_image (S : Finset ι) (y : ι → ℕ) :
    S.image (rank S y)=axis 0 S.card := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [axis_mem,zero_add]
    exact ⟨Nat.zero_le _,card_lt_card
      ⟨filter_subset _ _,fun g => self S y i (g hi)⟩⟩
  · rw [axis_card,card_image_of_injOn (rank_inj S y)]

/-- The jobs finishing before t account for the entire initial part
of the order preceding the block of active jobs. -/
private theorem consecutive (S : Finset ι) (y : ι → ℕ) (b t : ℕ) :
    ∃ p, ∀ i ∈ live S y b t, rank S y i ∈ axis p (live S y b t).card := by
  let E := S.filter (fun j => y j+b≤t)
  let A := live S y b t
  refine ⟨E.card,?_⟩
  intro i hi
  obtain ⟨mem,lo,up⟩ := mem_filter.mp hi
  have low : E⊆prior S y i := by
    intro j hj
    obtain ⟨f,h⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨f,Or.inl (by omega)⟩
  have high : prior S y i ⊂ E ∪ A := by
    refine ⟨?_,fun sub => self S y i (sub (mem_union.mpr (Or.inr hi)))⟩
    intro j hj
    obtain ⟨f,h⟩ := mem_filter.mp hj
    have early := h.elim le_of_lt (fun g => g.1.le)
    apply mem_union.mpr
    rcases le_or_gt (y j+b) t with e|e
    · exact Or.inl (mem_filter.mpr ⟨f,e⟩)
    · exact Or.inr (mem_filter.mpr ⟨f,early.trans lo,e⟩)
  exact axis_mem.mpr ⟨card_le_card low,(card_lt_card high).trans_le (card_union_le E A)⟩

private theorem periods (hm : 0<m) (p n : ℕ) :
    (res m 0 (axis p (m*n))).card≤n := by
  induction n with
  | zero => simp [res,axis]
  | succ n ih =>
    have sub : res m 0 (axis p (m*(n+1))) ⊆
        res m 0 (axis p (m*n)) ∪ res m 0 (axis (p+m*n) m) := by
      intro a ha
      simp only [res,mem_filter,axis_mem,mem_union,Nat.mul_succ] at ha ⊢
      omega
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ih (one_hit _ _ _ hm).le))

theorem every_mth (S : Finset ι) (y : ι → ℕ) (hm : 0<m) :
    ∃ T⊆S, S.card≤m*T.card ∧ m*T.card<S.card+m ∧
      ∀ b t n : ℕ, (live S y b t).card≤m*n → (live T y b t).card≤n := by
  let T := S.filter (fun i => rank S y i%m=0)
  have sub : T⊆S := filter_subset _ _
  have eq : T.image (rank S y)=res m 0 (axis 0 S.card) := by
    rw [← rank_image S y]
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_image.mpr ⟨j,a,rfl⟩,b⟩
    · intro hi
      obtain ⟨mem,e⟩ := mem_filter.mp hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,e⟩,rfl⟩
  have total : S.card≤m*T.card ∧ m*T.card<S.card+m := by
    have r := residue_count hm S.card
    rw [← eq,card_image_of_injOn ((rank_inj S y).mono sub)] at r
    have e := Nat.div_add_mod S.card m
    have u := Nat.mod_lt S.card hm
    by_cases h : 0<S.card%m
    · rw [if_pos h] at r
      rw [show T.card=S.card/m+1 by omega,mul_add,mul_one]
      omega
    · rw [if_neg h] at r
      rw [show T.card=S.card/m by omega]
      omega
  refine ⟨T,sub,total.1,total.2,?_⟩
  intro b t n bound
  obtain ⟨p,block⟩ := consecutive S y b t
  have keep : (live T y b t).image (rank S y)⊆res m 0 (axis p (m*n)) := by
    intro j hj
    obtain ⟨i,h,rfl⟩ := mem_image.mp hj
    obtain ⟨hi,f⟩ := mem_filter.mp h
    have mem : i ∈ live S y b t := mem_filter.mpr ⟨sub hi,f⟩
    have := axis_mem.mp (block i mem)
    exact mem_filter.mpr ⟨axis_mem.mpr ⟨this.1,by omega⟩,(mem_filter.mp hi).2⟩
  have small := (card_le_card keep).trans (periods hm p n)
  rw [card_image_of_injOn ((rank_inj S y).mono ((live_sub _ _ _ _).trans sub))] at small
  exact small

private theorem capacity {h v : ℕ} (hp : 0<P)
    (cap : h*R+v*P≤P*R) (mode : R=m*P ∨ R=m*P+1 ∧ v<R) :
    m*h+v≤m*P := by
  rcases mode with eq|⟨eq,lt⟩
  · subst R
    apply Nat.le_of_mul_le_mul_right _ hp
    linarith only [cap]
  · subst R
    by_cases zero : h=0
    · rw [zero,mul_zero,zero_add]
      omega
    by_contra bad
    have cost := Nat.mul_le_mul_right P (show m*P+1≤m*h+v by omega)
    linarith only [cap,cost,show 0<h by omega]

/-- Keep all horizontal intervals and enough vertical representatives.
The surviving intervals have ordinary multiplicity at most P. -/
theorem Timeline.select (f : Timeline a b P R H C D y) (hm : 0<m) (hp : 0<P)
    (mode : R=m*P ∨ R=m*P+1 ∧ ∀ t, (live D y b t).card<R) :
    ∃ T⊆D, D.card≤m*T.card ∧ m*T.card<D.card+m ∧
      ∀ t, (live C y a t).card+(live T y b t).card≤P := by
  obtain ⟨T,sub,lo,hi,step⟩ := every_mth D y hm
  refine ⟨T,sub,lo,hi,?_⟩
  intro t
  have c := capacity hp (f.bound t) (mode.imp id (fun h => ⟨h.1,h.2 t⟩))
  have low : (live C y a t).card≤P := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_right _ _).trans c) hm
  have high := step b t (P-(live C y a t).card) (by rw [Nat.mul_sub]; omega)
  omega

#print axioms every_mth
#print axioms Timeline.select
end PalletLoading.Support.Sampling.Profile
