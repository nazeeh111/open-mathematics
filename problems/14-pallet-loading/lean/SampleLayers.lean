import SampleReal

/-! Grid certificates that retain both orientation counts, including
through the conversion to real lower-left coordinates. -/

namespace PalletLoading.Support.Sampling.Progression
open AxisChange Finset

variable {W H A B a b k l K L c d : ℕ}

/-- A packing with exactly k tiles of width b and l of width a. -/
def RealSplit (W H a b k l : ℕ) : Prop :=
  ∃ o : Fin (k+l) → Bool, count o false=k ∧ count o true=l ∧
    ∃ x y, Fits (fun t : ℤ => (t : ℝ)) (fun u t => u+(t:ℝ)) W H
      (fun i => (size a b (o i):ℤ)) (fun i => (size b a (o i):ℤ)) x y

theorem real_split_iff :
    RealSplit W H a b k l ↔ ∃ o : Fin (k+l) → Bool, count o false=k ∧
      count o true=l ∧ Oriented W H a b b a o := by
  unfold RealSplit
  refine exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [real_packing_iff_integer]
  constructor
  · rintro ⟨x,y,f,s⟩
    refine ⟨fun i => (x i).toNat,fun i => (y i).toNat,?_,?_⟩
    · intro i
      have h := f i
      change 0≤x i ∧ 0≤y i ∧ x i+size a b (o i)≤(W:ℤ) ∧ y i+size b a (o i)≤(H:ℤ) at h
      dsimp only
      omega
    · intro i j ne
      have p := f i
      have q := f j
      have h := s i j ne
      change 0≤x i ∧ 0≤y i ∧ x i+size a b (o i)≤(W:ℤ) ∧ y i+size b a (o i)≤(H:ℤ) at p
      change 0≤x j ∧ 0≤y j ∧ x j+size a b (o j)≤(W:ℤ) ∧ y j+size b a (o j)≤(H:ℤ) at q
      change x i+size a b (o i)≤x j ∨ x j+size a b (o j)≤x i ∨
        y i+size b a (o i)≤y j ∨ y j+size b a (o j)≤y i at h
      dsimp only
      omega
  · rintro ⟨x,y,f,s⟩
    refine ⟨fun i => (x i:ℤ),fun i => (y i:ℤ),?_,?_⟩
    · intro i
      change 0≤(x i:ℤ) ∧ 0≤(y i:ℤ) ∧ (x i:ℤ)+size a b (o i)≤W ∧ (y i:ℤ)+size b a (o i)≤H
      have := f i
      omega
    · intro i j ne
      change (x i:ℤ)+size a b (o i)≤x j ∨ (x j:ℤ)+size a b (o j)≤x i ∨
        (y i:ℤ)+size b a (o i)≤y j ∨ (y j:ℤ)+size b a (o j)≤y i
      have := s i j ne
      omega

theorem RealSplit.packs (p : RealSplit W H a b k l) : RealPacks W H a b (k+l) := by
  obtain ⟨o,_,_,t⟩ := real_split_iff.mp p
  exact original.mpr ⟨o,t⟩

theorem RealSplit.tables (ha : 0<a) (hb : 0<b) (p : RealSplit W H a b k l) :
    RealTable W H a b k l ∧ RealTable W H b a l k := by
  obtain ⟨o,kc,lc,t⟩ := real_split_iff.mp p
  let q := fun i => !(o i)
  have turn : Oriented W H b a a b q := by
    obtain ⟨x,y,f,s⟩ := t
    have r (u v : ℕ) (i) : size u v (q i) = size v u (o i) := by
      unfold q
      cases o i <;> rfl
    refine ⟨x,y,?_,?_⟩
    · simp only [r]
      exact f
    · simp only [r]
      exact s
  have e (b : Bool) : count q b = count o (!b) := by
    unfold count
    refine sum_congr rfl fun i _ => ?_
    unfold q
    cases b <;> cases o i <;> rfl
  constructor
  · simpa only [kc,lc] using (real_iff ha hb).mpr (table_of_oriented ha hb t)
  · simpa only [e,Bool.not_true,Bool.not_false,kc,lc] using
      (real_iff hb ha).mpr (table_of_oriented hb ha turn)

/-- Each leaf is one rectangular grid. Joins cut parallel to an axis.
Extra unused strips are allowed. -/
inductive GridPlan (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | grid (o : Bool) (c r : ℕ) :
      GridPlan a b (c*size a b o) (r*size b a o) 1
        (if o then 0 else c*r) (if o then c*r else 0)
  | beside {W H U c d k l K L} :
      GridPlan a b W H c k l → GridPlan a b U H d K L →
      GridPlan a b (W+U) H (c+d) (k+K) (l+L)
  | above {W H V c d k l K L} :
      GridPlan a b W H c k l → GridPlan a b W V d K L →
      GridPlan a b W (H+V) (c+d) (k+K) (l+L)
  | pad {W H U V c k l} :
      GridPlan a b W H c k l → W≤U → H≤V → GridPlan a b U V c k l

private def Placement (W H a b k l : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (o : I → Bool) (x y : I → ℕ),
    (∑ i, if o i=false then (1:ℕ) else 0)=k ∧
    (∑ i, if o i=true then (1:ℕ) else 0)=l ∧
    (∀ i, x i+size a b (o i)≤W ∧ y i+size b a (o i)≤H) ∧
    ∀ i j, i≠j → x i+size a b (o i)≤x j ∨ x j+size a b (o j)≤x i ∨
      y i+size b a (o i)≤y j ∨ y j+size b a (o j)≤y i

private theorem Placement.turn (p : Placement W H a b k l) : Placement H W b a k l := by
  obtain ⟨I,t,o,x,y,h,z,f,s⟩ := p
  refine ⟨I,t,o,y,x,h,z,fun i => (f i).symm,?_⟩
  intro i j ne
  have := s i j ne
  omega

private theorem Placement.beside (p : Placement W H a b k l) (q : Placement A H a b K L) :
    Placement (W+A) H a b (k+K) (l+L) := by
  obtain ⟨I,t,o,x,y,h,z,f,s⟩ := p
  obtain ⟨J,u,g,v,w,i,j,d,r⟩ := q
  refine ⟨I ⊕ J,inferInstance,Sum.elim o g,Sum.elim x (fun a => W+v a),
    Sum.elim y w,?_,?_,?_,?_⟩
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,h,i]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,z,j]
  · rintro (a|a)
    · exact ⟨(f a).1.trans (Nat.le_add_right _ _),(f a).2⟩
    · have := d a
      simp only [Sum.elim_inr]
      omega
  · rintro (a|a) (b|b) ne
    · exact s a b (fun h => ne (congrArg Sum.inl h))
    · exact Or.inl ((f a).1.trans (Nat.le_add_right _ _))
    · exact Or.inr (Or.inl ((f b).1.trans (Nat.le_add_right _ _)))
    · have := r a b (fun h => ne (congrArg Sum.inr h))
      simp only [Sum.elim_inr]
      omega

private theorem ends {i j : ℕ} (w : ℕ) (lt : i<j) : i*w+w≤j*w := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ lt

private theorem placed (h : GridPlan a b W H c k l) : Placement W H a b k l := by
  induction h with
  | grid o c r =>
    refine ⟨Fin c × Fin r,inferInstance,fun _ => o,
      fun i => i.1.val*size a b o,fun i => i.2.val*size b a o,?_,?_,?_,?_⟩
    · cases o <;> simp
    · cases o <;> simp
    · intro i
      exact ⟨ends _ i.1.isLt,ends _ i.2.isLt⟩
    · rintro ⟨i,j⟩ ⟨s,t⟩ ne
      rcases lt_trichotomy i.val s.val with e|e|e
      · exact Or.inl (ends _ e)
      · have same := Fin.ext e
        subst s
        rcases lt_trichotomy j.val t.val with f|f|f
        · exact Or.inr (Or.inr (Or.inl (ends _ f)))
        · exact False.elim (ne (by rw [Fin.ext f]))
        · exact Or.inr (Or.inr (Or.inr (ends _ f)))
      · exact Or.inr (Or.inl (ends _ e))
  | beside _ _ p q => exact p.beside q
  | above _ _ p q => exact (p.turn.beside q.turn).turn
  | pad _ w h p =>
    obtain ⟨I,t,o,x,y,k,l,f,s⟩ := p
    exact ⟨I,t,o,x,y,k,l,fun i => ⟨(f i).1.trans w,(f i).2.trans h⟩,s⟩

theorem GridPlan.sound (h : GridPlan a b W H c k l) : RealSplit W H a b k l := by
  classical
  obtain ⟨I,t,o,x,y,m,n,f,s⟩ := placed h
  have card : Fintype.card I=k+l := by
    rw [← m,← n,← sum_add_distrib]
    have one (i : I) : (if o i=false then (1:ℕ) else 0) +
        (if o i=true then (1:ℕ) else 0) = 1 := by cases o i <;> simp
    rw [sum_congr rfl (fun i _ => one i)]
    simp
  let e := (Fintype.equivFinOfCardEq card).symm
  apply real_split_iff.mpr
  refine ⟨o ∘ e,?_,?_,x ∘ e,y ∘ e,fun i => f (e i),
    fun i j ne => s (e i) (e j) (fun eq => ne (e.injective eq))⟩
  · exact (e.sum_comp (fun i => if o i=false then (1:ℕ) else 0)).trans m
  · exact (e.sum_comp (fun i => if o i=true then (1:ℕ) else 0)).trans n

#print axioms real_split_iff
#print axioms RealSplit.packs
#print axioms RealSplit.tables
#print axioms GridPlan.sound
end PalletLoading.Support.Sampling.Progression
