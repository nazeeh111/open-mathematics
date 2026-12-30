import PeakCover

/-! Assemble one inexpensive layer across all blocks. The selected
tiles never meet clean nonpeaks, so a tile chosen for one block
cannot contribute a second time to another block. -/
namespace PalletLoading.Central.Columns
open Finset Lines

variable {n d Q u v m x y z : ℕ} {Z : Fin n → Box} {D : ℕ → ℕ}
  {P R F : Finset ℕ} {I K : Finset (Fin n)} {U V : ℕ → ℕ}

def amount (d Q : ℕ) (U : ℕ → ℕ) :=
  ∑ x∈range (wall d Q), U x*Circle.charge (side d) (x%side d)

structure Portion (d Q u v : ℕ) (Z : Fin n → Box) (D : ℕ→ℕ)
    (P : Finset ℕ) (I : Finset (Fin n)) (U : ℕ→ℕ) : Prop where
  placed : I⊆tiles Z P
  safe : ∀ i∈I,i∉tiles Z (flats d Q Z D)
  paid : ∀ x,0<U x → x∈P ∧ side d-30≤x%side d
  once : ∀ x∈P,hits Z I x + U x=1
  budget : (7-u*v)*amount d Q U ≤ ∑ x∈P,capacity Z d u v x

theorem Clean.lay (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (sub : P⊆highs d Q Z D) (same : together (flats d Q Z D) P) :
    ∃ I U, Portion d Q u v Z D P I U := by
  obtain ⟨t,ts,ok,safe,cost⟩ := s.one_block h g sub same
  let U (x : ℕ) := if x∈P then artificial Z d t x else 0
  refine ⟨t.toLeft,U,?_,?_,?_,?_,?_⟩
  · exact (subset_disjSum.mp ts).1
  · intro i hi bad
    exact safe _ (mem_toLeft.mp hi) (inl_mem_disjSum.mpr bad)
  · intro x pos
    by_cases xP : x∈P
    · rw [show U x=artificial Z d t x from if_pos xP] at pos
      obtain ⟨p,hp⟩ := card_pos.mp pos
      obtain ⟨chosen,live⟩ := mem_inter.mp hp
      have no : p∉marked u v := fun bad => safe _ (mem_toRight.mp chosen) (inr_mem_disjSum.mpr bad)
      exact ⟨xP,((s.label_bound (sub xP) live).2 no).1⟩
    · simp [U,xP] at pos
  · intro x hx
    rw [show U x=artificial Z d t x from if_pos hx]
    exact ok x hx
  · have inside : P⊆range (wall d Q) := fun _ hx => mem_range.mpr (high_iff.mp (sub hx)).1
    unfold amount
    rw [← sum_subset inside (by intro x _ no; simp [U,no])]
    have e : (∑ x ∈ P, U x*Circle.charge (side d) (x%side d)) =
        ∑ x ∈ P, artificial Z d t x*Circle.charge (side d) (x%side d) :=
      sum_congr rfl fun x hx => by rw [show U x=artificial Z d t x from if_pos hx]
    rw [e]
    exact cost

def separate (F P R : Finset ℕ) :=
  ∀ x∈P, ∀ y∈R, before F x≠before F y

theorem separate.disjoint (diff : separate F P R) : Disjoint P R :=
  disjoint_left.mpr fun x hx rx => diff x hx x rx rfl

theorem Portion.union (l : Portion d Q u v Z D P I U) (r : Portion d Q u v Z D R K V)
    (diff : separate (flats d Q Z D) P R) :
    Portion d Q u v Z D (P∪R) (I∪K) (fun x => U x+V x) := by
  constructor
  · intro i hi
    rcases mem_union.mp hi with left|right
    · obtain ⟨z,hz,tz⟩ := tiles_mem.mp (l.placed left)
      exact tiles_mem.mpr ⟨z,mem_union_left _ hz,tz⟩
    · obtain ⟨z,hz,tz⟩ := tiles_mem.mp (r.placed right)
      exact tiles_mem.mpr ⟨z,mem_union_right _ hz,tz⟩
  · intro i hi
    exact (mem_union.mp hi).elim (l.safe i) (r.safe i)
  · intro x pos
    rcases (show 0<U x ∨ 0<V x by omega) with left|right
    · have e := l.paid x left
      exact ⟨mem_union_left _ e.1,e.2⟩
    · have e := r.paid x right
      exact ⟨mem_union_right _ e.1,e.2⟩
  · intro x hx
    rcases mem_union.mp hx with left|right
    · have zero : V x=0 := by
        by_contra! nz
        exact diff x left x (r.paid x (by omega)).1 rfl
      rw [hit_union_left (tiles_vanish r.placed r.safe (diff x left)),zero,add_zero]
      exact l.once x left
    · have zero : U x=0 := by
        by_contra! nz
        exact diff x (l.paid x (by omega)).1 x right rfl
      have no := tiles_vanish l.placed l.safe (x:=x)
        (fun y hy => (diff y hy x right).symm)
      rw [union_comm,hit_union_left no,zero,zero_add]
      exact r.once x right
  · have e : amount d Q (fun x => U x+V x)=amount d Q U+amount d Q V := by
      simp only [amount,add_mul,sum_add_distrib]
    rw [e,mul_add,sum_union diff.disjoint]
    exact Nat.add_le_add l.budget r.budget

theorem Clean.layers (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (k : ℕ) (sub : P⊆highs d Q Z D) (bound : P.card≤k) :
    ∃ I U, Portion d Q u v Z D P I U := by
  induction k generalizing P with
  | zero =>
    have e : P=∅ := card_eq_zero.mp (by omega)
    exact s.lay h g sub (by simp [e,together])
  | succ k ih =>
    rcases P.eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact s.lay h g sub (by simp [e,together])
    let F := flats d Q Z D
    let R := P.filter (fun y => before F y=before F x)
    have trim : R⊆P := filter_subset _ _
    have step : x∈R := mem_filter.mpr ⟨hx,rfl⟩
    have same : together F R := by
      intro y hy z hz
      have l : before F y=before F x := (mem_filter.mp hy).2
      have r : before F z=before F x := (mem_filter.mp hz).2
      exact l.trans r.symm
    have short : (P \ R).card ≤ k := by
      have pos := card_pos.mpr (show R.Nonempty from ⟨x,step⟩)
      rw [card_sdiff trim]
      omega
    have dis : separate F R (P \ R) := by
      intro y hy z hz near
      have e : before F y=before F x := (mem_filter.mp hy).2
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,near.symm.trans e⟩)
    obtain ⟨I,U,left⟩ := s.lay h g (trim.trans sub) same
    obtain ⟨K,V,right⟩ := ih (P:=P \ R) (fun _ hu => sub (mem_sdiff.mp hu).1) short
    have join := left.union right dis
    rw [union_sdiff_of_subset trim] at join
    exact ⟨_,_,join⟩

theorem Clean.restore (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (p : Portion d Q u v Z D (highs d Q Z D) I U) :
    Choice d Q Z D I U := by
  constructor
  · intro x hx
    by_cases yes : x∈highs d Q Z D
    · exact (p.once x yes).trans (high_iff.mp yes).2.2.symm
    have f : x∈flats d Q Z D := mem_sdiff.mpr ⟨hx,yes⟩
    have empty : I.filter (fun i => touch Z i x)=∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact p.safe i a (tiles_mem.mpr ⟨x,f,b⟩)
    have zero : U x=0 := by
      by_contra! nz
      exact yes (p.paid x (by omega)).1
    rw [hits,empty,card_empty,zero,(s.flat_low h g f).1]
  · intro x _ up
    have e := p.paid x up
    exact ⟨e.2,(high_iff.mp e.1).2.1⟩

/-- The physical packing and the clean-sample table cannot coexist. -/
theorem Clean.impossible (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d)) : False := by
  obtain ⟨I,U,p⟩ := s.layers h g _ (Subset.rfl : highs d Q Z D ⊆ highs d Q Z D) le_rfl
  have need := s.demand h g (s.restore h g p)
  exact (not_le.mpr need) (p.budget.trans (s.supply h))

#print axioms Clean.lay
#print axioms Portion.union
#print axioms Clean.layers
#print axioms Clean.restore
#print axioms Clean.impossible
end PalletLoading.Central.Columns
