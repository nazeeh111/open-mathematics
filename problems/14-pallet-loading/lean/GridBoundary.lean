import GridCertificate

/-! Boundary cases and compaction down to a pair of filling sums. -/
namespace PalletLoading.Grids
open Finset Lines

variable {a b W H n : ℕ}

private theorem short_count {u v : ℕ}
    (hu : 0<u) (hv : 0<v)
    (x y : Fin n → ℕ)
    (fits : ∀ i, x i+u ≤ W ∧ y i+v ≤ H)
    (sep : ∀ i j, i≠j → x i+u ≤ x j ∨ x j+u ≤ x i ∨ y i+v ≤ y j ∨ y j+v ≤ y i) :
    n*(u*v) ≤ (W/u*u)*(H/v*v) := by
  have move (p q t : ℕ) (ht : 0<t) (h : p+t ≤ q) : p/t < q/t := by
    have e : (p+t)/t ≤ q/t := Nat.div_le_div_right h
    rw [Nat.add_div_right _ ht] at e
    exact e
  let j (i : Fin n) : Fin (W/u) × Fin (H/v) :=
    (⟨x i/u,move _ _ _ hu (fits i).1⟩,⟨y i/v,move _ _ _ hv (fits i).2⟩)
  have inj : Function.Injective j := by
    intro i k e
    have ex : x i/u = x k/u := congrArg (fun z => z.1.val) e
    have ey : y i/v = y k/v := congrArg (fun z => z.2.val) e
    by_contra ne
    rcases sep i k ne with h|h|h|h
    · exact (ne_of_lt (move _ _ _ hu h)) ex
    · exact (ne_of_lt (move _ _ _ hu h)) ex.symm
    · exact (ne_of_lt (move _ _ _ hv h)) ey
    · exact (ne_of_lt (move _ _ _ hv h)) ey.symm
  have c := Fintype.card_le_of_injective j inj
  simp only [Fintype.card_prod,Fintype.card_fin] at c
  exact (Nat.mul_le_mul_right (u*v) c).trans_eq (by ring)

theorem one_orientation (ha : 0<a) (hb : 0<b)
    (p : RealPacks W H a b n) (h : W<b ∨ H<b) :
    Cert W H a b 1 (n*(a*b)) := by
  obtain ⟨w,t,x,y,d,f,sep⟩ := real_iff_nat.mp p
  have aux {u v : ℕ} (hu : 0<u) (hv : 0<v)
      (al : (u=a ∧ v=b) ∨ (u=b ∧ v=a)) (e : ∀ i, w i=u ∧ t i=v) :
      Cert W H a b 1 (n*(a*b)) := by
    have c := short_count (W:=W) (H:=H) hu hv x y
      (by intro i; rw [← (e i).1,← (e i).2]; exact f i)
      (by intro i j ne; have z := sep i j ne; rwa [(e i).1,(e i).2,(e j).1,(e j).2] at z)
    have g : Aligned a b ⟨0,0,W/u*u,H/v*v⟩ := by
      rcases al with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩
      · exact Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩
    have fit : Within W H ⟨0,0,W/u*u,H/v*v⟩ := by
      simp only [Within,zero_add]
      exact ⟨Nat.div_mul_le_self _ _,Nat.div_mul_le_self _ _⟩
    have prod : u*v=a*b := by
      rcases al with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact mul_comm _ _
    rw [prod] at c
    exact (one _ g fit).weaken le_rfl c
  rcases h with z|z
  · apply aux ha hb (Or.inl ⟨rfl,rfl⟩)
    intro i
    have h₁ := f i
    have h₂ := d i
    omega
  · apply aux hb ha (Or.inr ⟨rfl,rfl⟩)
    intro i
    have h₁ := f i
    have h₂ := d i
    omega

theorem compact (a b W : ℕ) (h : b≤W) :
    ∃ t, b≤t ∧ t≤W ∧ (∃ i j : ℕ, t=i*a+j*b) ∧ AxisChange.FitsInto W a b t a b := by
  classical
  let S := (range (W+1)).filter (fun t => ∃ i j : ℕ, t=i*a+j*b)
  have mem : b ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),0,1,by simp⟩
  let t := S.max' ⟨b,mem⟩
  have ht := mem_filter.mp (S.max'_mem ⟨b,mem⟩)
  exact ⟨t, le_max' _ _ mem, Nat.le_of_lt_succ (mem_range.mp ht.1), ht.2,
    fun i j o => le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),i,j,rfl⟩)⟩

#print axioms one_orientation
#print axioms compact
end PalletLoading.Grids
