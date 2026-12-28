import ColumnFront

/-! A boundary with n steps. An ordinary join sweeps each step
horizontally. A layer adds vertical grids between the vacancy intervals. -/

namespace PalletLoading.Staggered
open Finset

variable {W a b d n c v w : ℕ} {f g L R : ℕ → ℕ}

def tail (E : ℕ → ℕ) (j : ℕ) := E (j+1)

def sky : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, v, _, _, _ => v
  | n+1, v, d, E, i => if i < E 0 then sky n (v+d) d (tail E) i else v

def Ordered : ℕ → ℕ → (ℕ → ℕ) → Prop
  | 0, _, _ => True
  | n+1, w, E => E 0 ≤ w ∧ Ordered n (E 0) (tail E)

theorem Ordered.outside (o : Ordered n w L) (x : ℕ) (u : w ≤ x) :
    sky n v d L x = v := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Ordered] at o
    simp [sky,not_lt.mpr (o.1.trans u)]

theorem Ordered.inc (o : Ordered n w L) (ge : w ≤ W) :
    Ordered n W L := by
  cases n with
  | zero => exact True.intro
  | succ n =>
    rw [Ordered] at o ⊢
    exact ⟨o.1.trans ge,o.2⟩

def GridStep (b n : ℕ) (L R : ℕ → ℕ) : Prop :=
  ∀ j, j < n → L j ≤ R j ∧ b ∣ R j - L j

theorem horizontalAux (p : Front W a b f c) (room : w ≤ W)
    (low : ∀ i, i < w → f i = sky n v d L i)
    (top : ∀ i, i < w → g i = sky n v d R i)
    (rest : ∀ i, w ≤ i → i < W → f i = g i)
    (al : a ∣ d) (l : Ordered n w L) (r : Ordered n w R)
    (right : GridStep b n L R) : Front W a b g c := by
  induction n generalizing w f L R v with
  | zero =>
    apply p.change
    intro i hi
    by_cases u : i < w
    · rw [low i u,top i u]
      rfl
    exact rest i (by omega) hi
  | succ n ih =>
    rw [Ordered] at l r
    obtain ⟨lr,dv⟩ := right 0 (by omega)
    let m (i : ℕ) := if i < R 0 then sky n (v+d) d (tail L) i else f i
    have h0 := r.1.trans room
    have rise : Raise W f m (L 0) (R 0) v d := by
      refine ⟨lr,h0,?_,?_⟩
      · intro i _ lo hi
        have z := low i (hi.trans_le r.1)
        simp only [sky, if_neg (not_lt.mpr lo)] at z
        exact ⟨z,by simp only [m,if_pos hi];exact l.2.outside i lo⟩
      · intro i _ o
        rcases o with o|o
        · have h := o.trans_le lr
          simp only [m,if_pos h,low i (h.trans_le r.1),sky,if_pos o]
        simp only [m,if_neg (not_lt.mpr o)]
    have init := p.grid rise (Or.inr ⟨dv,al⟩)
    refine ih (w:=R 0) (L:=tail L) (R:=tail R) (v:=v+d) init h0 ?_ ?_ ?_
      (l.2.inc lr) r.2 ?_
    · intro i hi
      simp only [m,if_pos hi]
    · intro i hi
      rw [top i (hi.trans_le r.1)]
      simp only [sky,if_pos hi]
    · intro i lo hi
      simp only [m,if_neg (not_lt.mpr lo)]
      by_cases t : i < w
      · rw [low i t, top i t]
        simp only [sky,if_neg (not_lt.mpr lo),if_neg (not_lt.mpr (lr.trans lo))]
      exact rest i (by omega) hi
    · intro j hj
      exact right (j+1) (by omega)

theorem horizontal (p : Front W a b (sky n v d L) c) (al : a ∣ d)
    (l : Ordered n W L) (r : Ordered n W R)
    (right : GridStep b n L R) : Front W a b (sky n v d R) c :=
  horizontalAux p (le_refl W) (by intros; rfl) (by intros; rfl)
    (by intros; omega) al l r right

def Layer : ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | a, 0, w, _, _ => a ∣ w
  | a, n+1, w, R, L =>
     R 0 ≤ w ∧ L 0 ≤ R 0 ∧ a ∣ w-R 0 ∧ Layer a n (L 0) (tail R) (tail L)

def waste (n : ℕ) (R L : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range n, (R j-L j)

theorem Layer.ordered (t : Layer a n w R L) :
    Ordered n w R ∧ Ordered n w L := by
  induction n generalizing w R L with
  | zero => exact ⟨True.intro,True.intro⟩
  | succ n ih =>
    rw [Layer] at t
    obtain ⟨l,r,_,u⟩ := t
    obtain ⟨rr,ll⟩ := ih u
    rw [Ordered,Ordered]
    exact ⟨⟨l,rr.inc r⟩,r.trans l,ll⟩

/-- Allow a whole stack of vertical tiles in one position of the layer. -/
theorem verticalBlockAux {U : ℕ} (multiple : b ∣ U) (p : Front W a b f c) (room : w ≤ W)
    (low : ∀ i, i < w → f i = sky n v d R i)
    (top : ∀ i, i < w → g i = sky n (v+U) d L i)
    (rest : ∀ i, w ≤ i → i < W → f i = g i)
    (side : U = d+1) (ok : Layer a n w R L) :
    Front W a b g (c+waste n R L) := by
  induction n generalizing w f c v R L with
  | zero =>
    have r : Raise W f g 0 w v U := by
      refine ⟨by omega,room,?_,?_⟩
      · intro i _ _ hi
        exact ⟨low i hi,top i hi⟩
      · intro i hi u
        exact (rest i (by omega) hi).symm
    simp only [waste,range_zero,sum_empty,add_zero]
    exact p.grid r (Or.inl ⟨by rw [Nat.sub_zero];exact ok,multiple⟩)
  | succ n ih =>
    rw [Layer] at ok
    obtain ⟨r,l,dv,t⟩ := ok
    let f₁ (i : ℕ) := if i < R 0 then f i else g i
    let f₂ (i : ℕ) := if i < L 0 then f i else g i
    have rise : Raise W f f₁ (R 0) w v U := by
      refine ⟨r,room,?_,?_⟩
      · intro i _ lo hi
        simp only [f₁,if_neg (not_lt.mpr lo),low i hi,top i hi,sky,
          if_neg (not_lt.mpr (l.trans lo)),and_self]
      · intro i hi u
        rcases u with h|h
        · simp only [f₁,if_pos h]
        simp only [f₁,if_neg (not_lt.mpr (r.trans h)),rest i h hi]
    have hole : Raise W f₁ f₂ (L 0) (R 0) (v+d) 1 := by
      refine ⟨l,r.trans room,?_,?_⟩
      · intro i _ lo hi
        constructor
        · simp only [f₁,if_pos hi,low i (hi.trans_le r),sky]
          exact t.ordered.1.outside i lo
        · simp only [f₂,if_neg (not_lt.mpr lo),top i (hi.trans_le r),sky]
          omega
      · intro i _ u
        rcases u with h|h
        · simp only [f₁,f₂,if_pos h,if_pos (h.trans_le l)]
        simp only [f₁,f₂,if_neg (not_lt.mpr h),if_neg (not_lt.mpr (l.trans h))]
    have nxt := (p.grid rise (Or.inl ⟨dv,multiple⟩)).gap hole
    have z : c+waste (n+1) R L = c+(R 0-L 0)+waste n (tail R) (tail L) := by
      simp only [waste,sum_range_succ',tail]
      omega
    rw [z]
    refine ih (v:=v+d) nxt (l.trans (r.trans room)) ?_ ?_ ?_ t
    · intro i hi
      rw [show f₂ i = f i from if_pos hi,low i (hi.trans_le (l.trans r))]
      simp only [sky,if_pos (hi.trans_le l)]
    · intro i hi
      rw [top i (hi.trans_le (l.trans r))]
      simp only [sky,if_pos hi,show v+U+d=v+d+U by omega]
    · intro i hi _
      simp only [f₂,if_neg (not_lt.mpr hi)]

theorem verticalBlock {U : ℕ} (p : Front W a b (sky n v d R) c)
    (multiple : b ∣ U) (side : U = d+1) (ok : Layer a n W R L) :
    Front W a b (sky n (v+U) d L) (c+waste n R L) :=
  verticalBlockAux multiple p (le_refl W) (by intros; rfl) (by intros; rfl)
    (by intros; omega) side ok

theorem vertical (p : Front W a b (sky n v d R) c)
    (side : b = d+1) (ok : Layer a n W R L) :
    Front W a b (sky n (v+b) d L) (c+waste n R L) :=
  verticalBlock p (dvd_refl _) side ok

#print axioms horizontal
#print axioms verticalBlock
#print axioms vertical
end PalletLoading.Staggered
