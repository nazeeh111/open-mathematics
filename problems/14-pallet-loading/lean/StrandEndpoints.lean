import StrandSweep

/-!
Both searches use the same finite graph after reflecting time for the search
from the right. Their union gives the least forced set. The endpoint extension
may additionally fill a gap when both ends are true. It preserves precisely
the two endpoint slices on which any seam constraints can depend.
-/

namespace PalletLoading.Strands

def reflect (n : ℕ) (f : Bits) : Bits := fun i j k => f i j (n-k)

def leftCal (l : ℤ) (c : Calendar) : Calendar :=
  fun i j => fromLeft l (c i j)

def rightCal (l : ℤ) (n : ℕ) (c : Calendar) : Calendar :=
  fun i j => fromRight (l+n) (c i j)

def visible (n : ℕ) (lo hi : Table) : Bits :=
  fun i j k => k < lo i j ∨ n-k < hi i j

def before (n : ℕ) (lo hi : Table) : Bits :=
  fun i j k => (0 < lo i j ∧ 0 < hi i j) ∨ visible n lo hi i j k

def extend (n : ℕ) (f : Bits) : Bits :=
  fun i j k => (f i j 0 ∧ f i j n) ∨ f i j k

def forward (n : ℕ) (p l : ℤ) (c : Calendar) (t : Table) : Table :=
  sweep n p (leftCal l c) t

def backward (n : ℕ) (p l : ℤ) (c : Calendar) (u : Table) : Table :=
  sweep n p (rightCal l n c) u

variable {m w n i j k : ℕ} {l p : ℤ} {c d : Calendar} {s f g : Bits} {t u lo hi : Table}

theorem Valid.reflect_of (hf : Valid m w n p c f)
    (hc : ∀ i j k, k < n → (cut p (d i j) (k+1) ↔ cut p (c i j) (n-k))) :
    Valid m w n p d (reflect n f) where
  stepI i j k ha hb _ h := hf.stepI _ _ _ ha hb (Nat.sub_le n k) h
  stepJ i j k ha hb _ h := hf.stepJ _ _ _ ha hb (Nat.sub_le n k) h
  hold i j k ha hb hk h := by
    have he : n-(k+1)+1 = n-k := by omega
    have hn := (hc i j k hk).not.mp h
    rw [←he] at hn
    have hh := hf.hold i j (n-(k+1)) ha hb (by omega) hn
    rw [he] at hh
    exact hh.symm

theorem Valid.reverse (hf : Valid m w n p (leftCal l c) f) :
    Valid m w n p (rightCal l n c) (reflect n f) := by
  apply hf.reflect_of
  intro i j k hk
  have hh := reflect_cut (l:=l) (p:=p) (n:=n) (k:=n-k) (c i j) (by omega)
  rw [show n+1-(n-k) = k+1 by omega] at hh
  exact hh

theorem Valid.unreverse (hf : Valid m w n p (rightCal l n c) f) :
    Valid m w n p (leftCal l c) (reflect n f) := by
  apply hf.reflect_of
  intro i j k hk
  have hh := reflect_cut (l:=l) (p:=p) (n:=n) (k:=k+1) (c i j) (by omega)
  rw [show n+1-(k+1) = n-k by omega] at hh
  exact hh.symm

theorem Valid.union (hf : Valid m w n p c f) (hg : Valid m w n p c g) :
    Valid m w n p c (fun i j k => f i j k ∨ g i j k) where
  stepI _ _ _ a b h := Or.imp (hf.stepI _ _ _ a b h) (hg.stepI _ _ _ a b h)
  stepJ _ _ _ a b h := Or.imp (hf.stepJ _ _ _ a b h) (hg.stepJ _ _ _ a b h)
  hold _ _ _ a b h e := or_congr (hf.hold _ _ _ a b h e) (hg.hold _ _ _ a b h e)

theorem Valid.extended (hf : Valid m w n p c f) :
    Valid m w n p c (extend n f) where
  stepI _ _ _ a b h := Or.imp
    (And.imp (hf.stepI _ _ 0 a b (Nat.zero_le _)) (hf.stepI _ _ n a b (le_refl _)))
    (hf.stepI _ _ _ a b h)
  stepJ _ _ _ a b h := Or.imp
    (And.imp (hf.stepJ _ _ 0 a b (Nat.zero_le _)) (hf.stepJ _ _ n a b (le_refl _)))
    (hf.stepJ _ _ _ a b h)
  hold _ _ _ a b h e := or_congr Iff.rfl (hf.hold _ _ _ a b h e)

theorem Valid.congr_slice (hf : Valid m w n p c f)
    (he : ∀ i j k, i < m → j < w → k ≤ n → (g i j k ↔ f i j k)) :
    Valid m w n p c g where
  stepI i j k a b h h0 := (he _ _ _ a b h).mpr
    (hf.stepI i j k a b h ((he i j k (by omega) b h).mp h0))
  stepJ i j k a b h h0 := (he _ _ _ a b h).mpr
    (hf.stepJ i j k a b h ((he i j k a (by omega) h).mp h0))
  hold i j k a b h hx := (he i j k a b h.le).trans
    ((hf.hold _ _ _ a b h hx).trans (he i j (k+1) a b (by omega)).symm)

theorem before_eq (hk : k ≤ n) :
    before n lo hi i j k ↔ extend n (visible n lo hi) i j k := by
  unfold before extend visible
  omega

theorem before_valid (hf : Valid m w n p c (visible n lo hi)) :
    Valid m w n p c (before n lo hi) := by
  exact hf.extended.congr_slice (fun _ _ _ _ _ hk => before_eq hk)

theorem before_ends (h : k = 0 ∨ k = n) :
    before n lo hi i j k ↔ visible n lo hi i j k := by
  unfold before visible
  omega

theorem two_valid (l : ℤ) (c : Calendar) (hp : 0 < p)
    (ht : Bounded m w n t) (hu : Bounded m w n u) :
    Valid m w n p (leftCal l c)
      (visible n (forward n p l c t) (backward n p l c u)) :=
  (sweep_valid (leftCal l c) hp ht).union (sweep_valid (rightCal l n c) hp hu).unreverse

theorem two_covers (p l : ℤ) (c : Calendar)
    (ht : Bounded m w n t) (hu : Bounded m w n u) :
    Covers m w n (visible n t u)
      (visible n (forward n p l c t) (backward n p l c u)) := by
  intro i j k ha hb hk h
  exact h.imp (sweep_covers p (leftCal l c) ht _ _ _ ha hb hk)
    (sweep_covers p (rightCal l n c) hu _ _ _ ha hb (Nat.sub_le n k))

theorem two_forced (hp : 0 < p) (ht : Bounded m w n t) (hu : Bounded m w n u)
    (hf : Valid m w n p (leftCal l c) f) (hs : Covers m w n (visible n t u) f) :
    Covers m w n (visible n (forward n p l c t) (backward n p l c u)) f := by
  have hl : Covers m w n (fills t) f :=
    fun a b q ha hb hq he => hs a b q ha hb hq (Or.inl he)
  have hr : Covers m w n (fills u) (reflect n f) := by
    intro a b q ha hb hq he
    apply hs a b (n-q) ha hb (Nat.sub_le _ _)
    right
    rwa [show n-(n-q) = q by omega]
  intro i j k ha hb hk h
  rcases h with h | h
  · exact sweep_forced hp ht hf hl _ _ _ ha hb hk h
  · have h0 := sweep_forced hp hu hf.reverse hr i j (n-k) ha hb (Nat.sub_le _ _) h
    unfold reflect at h0
    rwa [show n-(n-k) = k by omega] at h0

theorem two_iff (hp : 0 < p) (ht : Bounded m w n t) (hu : Bounded m w n u)
    (ha : i < m) (hb : j < w) (hk : k ≤ n) :
    visible n (forward n p l c t) (backward n p l c u) i j k ↔
      Reach m w n p (leftCal l c) (visible n t u) i j k :=
  ⟨two_forced hp ht hu Reach.valid Reach.covers i j k ha hb hk,
   Reach.forced (two_valid l c hp ht hu) (two_covers p l c ht hu)⟩

def Change (f : Bits) (i j k : ℕ) : Prop := ¬(f i j k ↔ f i j (k+1))

theorem before_changes (hk : k < n) :
    Change (before n lo hi) i j k ↔
    (hi i j = 0 ∧ lo i j = k+1) ∨ (lo i j = 0 ∧ hi i j = n-k) := by
  unfold Change before visible
  omega

theorem before_unique {q : ℕ} (hk : k < n) (hq : q < n)
    (h : Change (before n lo hi) i j k) (e : Change (before n lo hi) i j q) : k = q := by
  rw [before_changes hk] at h
  rw [before_changes hq] at e
  omega

theorem before_eligible (hf : Valid m w n p c (visible n lo hi))
    (ha : i < m) (hb : j < w) (hk : k < n)
    (h : Change (before n lo hi) i j k) : cut p (c i j) (k+1) := by
  by_contra hn
  exact h ((before_valid hf).hold _ _ _ ha hb hk hn)

/-- A right-hand marker communicating a newly reached endpoint changes
    neither the visible truths nor the extended assignment. -/
def mark (n : ℕ) (lo hi : Table) : Table :=
  fun i j => if n < lo i j then max 1 (hi i j) else hi i j

theorem mark_visible (n : ℕ) (lo hi : Table) (hk : k ≤ n) :
    visible n lo (mark n lo hi) i j k ↔ visible n lo hi i j k := by
  unfold visible mark
  split <;> omega

theorem mark_visible_rev (n : ℕ) (lo hi : Table) (hk : k ≤ n) :
    visible n (mark n hi lo) hi i j k ↔ visible n lo hi i j k := by
  unfold visible mark
  split <;> omega

theorem mark_before (n : ℕ) (lo hi : Table) (hk : k ≤ n) :
    before n lo (mark n lo hi) i j k ↔ before n lo hi i j k := by
  simp only [before, visible, mark]
  split <;> omega

theorem mark_before_rev (n : ℕ) (lo hi : Table) (hk : k ≤ n) :
    before n (mark n hi lo) hi i j k ↔ before n lo hi i j k := by
  simp only [before, visible, mark]
  split <;> omega

/-- Endpoint forbiddances. Positive seeds may be arbitrary initial prefixes
    and suffixes. Tables with values zero and one are exactly endpoint seeds. -/
def Avoid (m w n : ℕ) (ban f : Bits) : Prop :=
  ∀ i j k, i < m → j < w → (k = 0 ∨ k = n) → ban i j k → ¬f i j k

theorem feasible_iff {ban : Bits} (hp : 0 < p)
    (ht : Bounded m w n t) (hu : Bounded m w n u) :
    (∃ f, Valid m w n p (leftCal l c) f ∧ Covers m w n (visible n t u) f ∧
      Avoid m w n ban f) ↔
    Avoid m w n ban (before n (forward n p l c t) (backward n p l c u)) := by
  constructor
  · rintro ⟨f,hf,hs,hd⟩ i j k ha hb hk he h
    exact hd i j k ha hb hk he (two_forced hp ht hu hf hs i j k ha hb
      (by omega) ((before_ends hk).mp h))
  · intro hd
    exact ⟨_, before_valid (two_valid l c hp ht hu),
      fun i j k ha hb hk h => Or.inr (two_covers p l c ht hu i j k ha hb hk h),hd⟩

end PalletLoading.Strands
