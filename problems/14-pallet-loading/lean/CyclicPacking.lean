import CyclicGeometry

namespace PalletLoading.Cyclic

/-- j selects a row. k selects a cyclically shifted block of the row.
The remaining indices are column and row within that block. -/
structure Index where
  j : ℕ
  k : ℕ
  c : ℕ
  r : ℕ

def Index.valid (T R N C D M : ℕ) (v : Index) : Prop :=
  v.j < T+R ∧ v.k < T+R ∧
    v.c < (if v.k < T then N else D) ∧ v.r < (if v.k < T then C else M)

abbrev Domain (T R N C D M : ℕ) :=
  Fin (T+R) × ((Fin T × Fin N × Fin C) ⊕ (Fin R × Fin D × Fin M))

def encode {T R N C D M : ℕ} : Domain T R N C D M → Index
  | (j, .inl (k, c, r)) => ⟨j, k, c, r⟩
  | (j, .inr (k, c, r)) => ⟨j, T+k.val, c, r⟩

theorem enc_valid {T R N C D M : ℕ} (z : Domain T R N C D M) :
    (encode z).valid T R N C D M := by
  rcases z with ⟨j,⟨k,c,r⟩|⟨k,c,r⟩⟩
  · simp only [Index.valid, encode]
    split <;> omega
  · simp only [Index.valid, encode]
    split <;> omega

theorem enc_inj {T R N C D M : ℕ} :
    Function.Injective (@encode T R N C D M) := by
  rintro ⟨j,⟨k,c,r⟩|⟨k,c,r⟩⟩ ⟨l,⟨q,d,s⟩|⟨q,d,s⟩⟩ h <;>
    simp [encode, Fin.ext_iff] at h ⊢ <;> omega

/-- Actual tile intervals. Use differences only for the grid boundaries. -/
def iCol (L : ℕ) (v : Index) : ℕ := col L v.j v.k
def tw (T a b : ℕ) (v : Index) : ℤ := if v.k < T then a else b
def th (T a b : ℕ) (v : Index) : ℤ := if v.k < T then b else a
def tx (L T D d a b : ℕ) (v : Index) : ℤ :=
  X L T D d (iCol L v) v.j + (v.c : ℤ) * tw T a b v
def ty (L T C e a b : ℕ) (v : Index) : ℤ :=
  Y L T C e (iCol L v) v.j + (v.r : ℤ) * th T a b v

variable {T R N C D M a b d e : ℕ}

private theorem loc (origin w : ℤ) (n c : ℕ) (h : c < n) (hw : 0 ≤ w) :
    origin ≤ origin + c*w ∧ origin + c*w + w ≤ origin + n*w := by
  have h₀ := mul_nonneg (show 0 ≤ (c : ℤ) by omega) hw
  have h₁ := mul_le_mul_of_nonneg_right (show (c : ℤ)+1 ≤ n by omega) hw
  rw [add_mul, one_mul] at h₁
  omega

theorem enclosed (hN : N*a = D*b+d) (hM : M*a = C*b+e)
    {v : Index} (h : v.valid T R N C D M) :
    let L := T+R
    let i := iCol L v
    i < L ∧ X L T (D*b) d i v.j ≤ tx L T (D*b) d a b v ∧
    tx L T (D*b) d a b v + tw T a b v ≤ X L T (D*b) d (i+1) v.j ∧
    Y L T (C*b) e i v.j ≤ ty L T (C*b) e a b v ∧
    ty L T (C*b) e a b v + th T a b v ≤ Y L T (C*b) e i (v.j+1) := by
  obtain ⟨hj,hk,hc,hr⟩ := h
  obtain ⟨hi,hx,hy⟩ := slot T R (D*b) d (C*b) e v.j v.k hj hk
  dsimp only [tx,ty,iCol]
  rw [hx,hy,← hN,← hM]
  refine ⟨hi, ?_⟩
  unfold tw th
  by_cases hkt : v.k < T
  · simp only [hkt,if_true, Nat.cast_mul] at hc hr ⊢
    exact ⟨(loc _ a N _ hc (by omega)).1,(loc _ a N _ hc (by omega)).2,
      loc _ b C _ hr (by omega)⟩
  · simp only [hkt,if_false, Nat.cast_mul] at hc hr ⊢
    exact ⟨(loc _ b D _ hc (by omega)).1,(loc _ b D _ hc (by omega)).2,
      loc _ a M _ hr (by omega)⟩

private theorem inGrid (z w : ℤ) (hw : 0 ≤ w) (c k : ℕ) (hne : c ≠ k) :
    z+c*w+w ≤ z+k*w ∨ z+k*w+w ≤ z+c*w := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact Or.inl (loc z w k c h hw).2
  · exact Or.inr (loc z w c k h hw).2

theorem tiles_separate (hN : N*a = D*b+d) (hM : M*a = C*b+e)
    {v z : Index} (hv : v.valid T R N C D M) (hz : z.valid T R N C D M) (ne : v ≠ z) :
    let x := tx (T+R) T (D*b) d a b
    let y := ty (T+R) T (C*b) e a b
    x v + tw T a b v ≤ x z ∨ x z + tw T a b z ≤ x v ∨
    y v + th T a b v ≤ y z ∨ y z + th T a b z ≤ y v := by
  dsimp only
  by_cases same : iCol (T+R) v = iCol (T+R) z ∧ v.j = z.j
  · have hk : v.k = z.k := by
      have h := same.1
      have hj := same.2
      have hvj := hv.1
      have hzj := hz.1
      have hvk := hv.2.1
      have hzk := hz.2.1
      unfold iCol col at h
      by_cases h₁ : v.k < v.j <;> by_cases h₂ : z.k < z.j <;>
        simp only [h₁, h₂, if_true, if_false] at h <;> omega
    have diff : v.c ≠ z.c ∨ v.r ≠ z.r := by
      have hj := same.2
      by_cases dc : v.c = z.c
      · right
        intro dr
        apply ne
        cases v; cases z
        simp only [Index.mk.injEq]
        exact ⟨hj,hk,dc,dr⟩
      · exact .inl dc
    unfold tx ty tw th
    rw [same.1,same.2,hk]
    rcases diff with dc|dr
    · rcases inGrid (X (T+R) T (D*b) d (iCol (T+R) z) z.j)
        (if z.k < T then (a : ℤ) else b) (by split <;> omega) _ _ dc with h|h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr (inGrid _ _ (by split <;> omega) _ _ dr))
  · have sv := enclosed hN hM hv
    have sz := enclosed hN hM hz
    have hne : iCol (T+R) v ≠ iCol (T+R) z ∨ v.j ≠ z.j := by omega
    rcases separated (T+R) T (D*b) d (C*b) e (by omega) hne with h|h|h|h
    · exact .inl (sv.2.2.1.trans (h.trans sz.2.1))
    · exact .inr (.inl (sz.2.2.1.trans (h.trans sv.2.1)))
    · exact .inr (.inr (.inl (sv.2.2.2.2.trans (h.trans sz.2.2.2.1))))
    · exact .inr (.inr (.inr (sz.2.2.2.2.trans (h.trans sv.2.2.2.1))))

/-- A uniform, nonexpanded formula for an actual family of tiles.
N,C,D,M denote grid counts, not physical side lengths. -/
theorem cyclic_real (T R N C D M a b d e : ℕ)
    (hN : N*a = D*b+d) (hM : M*a = C*b+e) :
    RealPacks (T*(N*a)+R*(D*b)) (R*(M*a)+T*(C*b)) a b
      ((T+R)*(T*(N*C)+R*(D*M))) := by
  classical
  let n := (T+R)*(T*(N*C)+R*(D*M))
  have hcard : Fintype.card (Domain T R N C D M) = n := by
    simp only [Domain,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,n]
  let g := (Fintype.equivFinOfCardEq hcard).symm
  let f := fun i : Fin n => encode (g i)
  have hf (i : Fin n) : (f i).valid T R N C D M := enc_valid (g i)
  refine ⟨fun i => tw T a b (f i), fun i => th T a b (f i), ?_,
    (real_packing_iff_integer _ _ _ _).mpr ?_⟩
  · intro i
    dsimp only [tw,th]
    split <;> simp
  refine ⟨fun i => tx (T+R) T (D*b) d a b (f i), fun i => ty (T+R) T (C*b) e a b (f i),
    ?_, ?_⟩
  · intro i
    have ho := hf i
    obtain ⟨hi,xl,xr,yl,yr⟩ := enclosed hN hM ho
    obtain ⟨x0,y0,x1,y1⟩ := bounds T R (D*b) d (C*b) e hi ho.1
    rw [← hN] at x1
    rw [← hM] at y1
    exact ⟨x0.trans xl,y0.trans yl,xr.trans x1,yr.trans y1⟩
  · intro i j hne
    exact tiles_separate hN hM (hf i) (hf j)
      (fun eq => hne (g.injective (enc_inj eq)))

theorem cyclic_area (T R N C D M a b d e : ℕ)
    (hN : N*a = D*b+d) (hM : M*a = C*b+e) :
    (T*(N*a)+R*(D*b)) * (R*(M*a)+T*(C*b)) =
    ((T+R)*(T*(N*C)+R*(D*M))) * (a*b) + R*T*d*e := by
  calc
    _ = (T*(D*b+d)+R*(D*b)) * (R*(C*b+e)+T*(C*b)) := by rw [hN,hM]
    _ = (T+R)*(T*((D*b+d)*(C*b))+R*((D*b)*(C*b+e))) + R*T*d*e := by ring
    _ = _ := by rw [← hN, ← hM]; ring

#print axioms cyclic_real
#print axioms cyclic_area

end PalletLoading.Cyclic
