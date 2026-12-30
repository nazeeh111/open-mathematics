import GridCertificate
import Mathlib.Algebra.BigOperators.Fin

/-!
# Geometry of an interleaved chain

A central grid is indexed by a vertex of a path. Each edge gives an upper
strip, a lower strip and a gap. The arrays are indexed from zero, so
`w i` is the upper boundary of central grid `i` (the paper's w_{i+1}).
A zero-length path is allowed. Its sole grid is the entire board.
-/

namespace PalletLoading.Chains
open Grids Lines Finset

structure Layout (W H l : ℕ) where
  p : Fin (l+1) → ℕ
  q : Fin (l+1) → ℕ
  z : Fin (l+1) → ℕ
  w : Fin (l+1) → ℕ
  p_zero : p 0 = 0
  z_zero : z 0 = 0
  q_last : q (Fin.last l) = W
  w_last : w (Fin.last l) = H
  pm : Monotone p
  qm : Monotone q
  zm : Monotone z
  wm : Monotone w
  pq : ∀ i, p i ≤ q i
  zw : ∀ i, z i ≤ w i
  sign : ∀ i : Fin l,
    (q i.castSucc ≤ p i.succ ∧ z i.succ ≤ w i.castSucc) ∨
    (p i.succ ≤ q i.castSucc ∧ w i.castSucc ≤ z i.succ)

abbrev Grid (l : ℕ) := Fin (l+1) ⊕ Fin l ⊕ Fin l
abbrev Piece (l : ℕ) := Grid l ⊕ Fin l

def area (r : Box) := r.w * r.h

variable {W H l a b n : ℕ}

theorem grid_count (l : ℕ) : Fintype.card (Grid l) = 3*l+1 := by
  simp only [Grid, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The signed product condition is exactly the local non-overlap test.
A bad sign forces a collision either between the consecutive central
grids or between the two strips of this step. -/
theorem local_test {p q z w P Q Z U : ℕ}
    (pp : p ≤ P) (qq : q ≤ Q) (zz : z ≤ Z) (ww : w ≤ U)
    (pq : p ≤ q) (PQ : P ≤ Q) (zw : z ≤ w) (ZU : Z ≤ U) (top : U ≤ H) :
    0 ≤ ((P : ℤ) - q) * ((w : ℤ) - Z) ↔
      Apart ⟨p,z,q-p,w-z⟩ ⟨P,Z,Q-P,U-Z⟩ ∧
      Apart ⟨p,w,P-p,H-w⟩ ⟨q,0,Q-q,Z⟩ := by
  rw [mul_nonneg_iff]
  simp only [Apart, Nat.add_sub_of_le pq, Nat.add_sub_of_le PQ,
    Nat.add_sub_of_le zw, Nat.add_sub_of_le ZU, Nat.add_sub_of_le pp,
    Nat.add_sub_of_le qq, Nat.add_sub_of_le (ww.trans top), Nat.zero_add]
  omega

theorem sign_iff (P q w Z : ℕ) :
    ((q ≤ P ∧ Z ≤ w) ∨ (P ≤ q ∧ w ≤ Z)) ↔ 0 ≤ ((P : ℤ)-q) * ((w : ℤ)-Z) := by
  rw [mul_nonneg_iff]
  omega

private theorem rev {u v : Box} (h : Apart u v) : Apart v u := by
  unfold Apart at h ⊢
  omega

private theorem west {u v : Box} (h : u.x + u.w ≤ v.x) : Apart u v := Or.inl h

private theorem south {u v : Box} (h : u.y + u.h ≤ v.y) : Apart u v :=
  Or.inr (Or.inr (Or.inl h))

private theorem edge_le (i : Fin l) : i.castSucc ≤ i.succ := Nat.le_succ _
private theorem before_or_after (k : Fin (l+1)) (i : Fin l) :
    k ≤ i.castSucc ∨ i.succ ≤ k := by
  change k.val ≤ i.val ∨ i.val + 1 ≤ k.val
  omega

namespace Layout

variable (D : Layout W H l)

def central (k : Fin (l+1)) : Box :=
  ⟨D.p k, D.z k, D.q k - D.p k, D.w k - D.z k⟩

def upper (i : Fin l) : Box :=
  ⟨D.p i.castSucc, D.w i.castSucc, D.p i.succ - D.p i.castSucc, H - D.w i.castSucc⟩

def lower (i : Fin l) : Box :=
  ⟨D.q i.castSucc, 0, D.q i.succ - D.q i.castSucc, D.z i.succ⟩

def gap (i : Fin l) : Box :=
  ⟨min (D.p i.succ) (D.q i.castSucc), min (D.z i.succ) (D.w i.castSucc),
   max (D.p i.succ) (D.q i.castSucc) - min (D.p i.succ) (D.q i.castSucc),
   max (D.z i.succ) (D.w i.castSucc) - min (D.z i.succ) (D.w i.castSucc)⟩

def grid : Grid l → Box := Sum.elim D.central (Sum.elim D.upper D.lower)
def piece : Piece l → Box := Sum.elim D.grid D.gap

private theorem q_bound (k : Fin (l+1)) : D.q k ≤ W :=
  (D.qm (Fin.le_last k)).trans_eq D.q_last

private theorem w_bound (k : Fin (l+1)) : D.w k ≤ H :=
  (D.wm (Fin.le_last k)).trans_eq D.w_last

private theorem central_x (k : Fin (l+1)) :
    (D.central k).x + (D.central k).w = D.q k := Nat.add_sub_of_le (D.pq k)

private theorem central_y (k : Fin (l+1)) :
    (D.central k).y + (D.central k).h = D.w k := Nat.add_sub_of_le (D.zw k)

private theorem upper_x (i : Fin l) :
    (D.upper i).x + (D.upper i).w = D.p i.succ := Nat.add_sub_of_le (D.pm (edge_le i))

private theorem lower_x (i : Fin l) :
    (D.lower i).x + (D.lower i).w = D.q i.succ := Nat.add_sub_of_le (D.qm (edge_le i))

private theorem lower_y (i : Fin l) :
    (D.lower i).y + (D.lower i).h = D.z i.succ := Nat.zero_add _

private theorem gap_x (i : Fin l) :
    (D.gap i).x + (D.gap i).w = max (D.p i.succ) (D.q i.castSucc) :=
  Nat.add_sub_of_le min_le_max

private theorem gap_y (i : Fin l) :
    (D.gap i).y + (D.gap i).h = max (D.z i.succ) (D.w i.castSucc) :=
  Nat.add_sub_of_le min_le_max

private theorem gap_x_bound (i : Fin l) : (D.gap i).x + (D.gap i).w ≤ D.q i.succ :=
  (D.gap_x i).le.trans (max_le (D.pq _) (D.qm (edge_le i)))

private theorem gap_y_bound (i : Fin l) : (D.gap i).y + (D.gap i).h ≤ D.w i.succ :=
  (D.gap_y i).le.trans (max_le (D.zw _) (D.wm (edge_le i)))

private theorem gap_left (i : Fin l) : D.p i.castSucc ≤ (D.gap i).x :=
  le_min (D.pm (edge_le i)) (D.pq _)

private theorem gap_bottom (i : Fin l) : D.z i.castSucc ≤ (D.gap i).y :=
  le_min (D.zm (edge_le i)) (D.zw _)

/-- Containment includes all gaps, even when either extent is zero. -/
theorem within : ∀ u, Within W H (D.piece u) := by
  rintro ((k|i|i)|i)
  · exact ⟨(D.central_x k).le.trans (D.q_bound k), (D.central_y k).le.trans (D.w_bound k)⟩
  · exact ⟨(D.upper_x i).le.trans ((D.pq _).trans (D.q_bound _)),
      (Nat.add_sub_of_le (D.w_bound i.castSucc)).le⟩
  · exact ⟨(D.lower_x i).le.trans (D.q_bound _),
      (D.lower_y i).le.trans ((D.zw _).trans (D.w_bound _))⟩
  · exact ⟨(D.gap_x_bound i).trans (D.q_bound _), (D.gap_y_bound i).trans (D.w_bound _)⟩

/- The sign of the first intervening edge separates any two central grids.
Either its horizontal step clears the earlier grid or its vertical step does. -/
private theorem central_lt (k m : Fin (l+1)) (lt : k < m) :
    Apart (D.central k) (D.central m) := by
  let i : Fin l := ⟨k.val, by omega⟩
  have h : i.succ ≤ m := lt
  rcases D.sign i with ⟨x,_⟩ | ⟨_,y⟩
  · exact west ((D.central_x k).le.trans (x.trans (D.pm h)))
  · exact south ((D.central_y k).le.trans (y.trans (D.zm h)))

private theorem central_upper (k : Fin (l+1)) (i : Fin l) :
    Apart (D.central k) (D.upper i) := by
  rcases before_or_after k i with h|h
  · exact south ((D.central_y k).le.trans (D.wm h))
  · exact rev (west ((D.upper_x i).le.trans (D.pm h)))

private theorem central_lower (k : Fin (l+1)) (i : Fin l) :
    Apart (D.central k) (D.lower i) := by
  rcases before_or_after k i with h|h
  · exact west ((D.central_x k).le.trans (D.qm h))
  · exact rev (south ((D.lower_y i).le.trans (D.zm h)))

private theorem upper_lower (i j : Fin l) : Apart (D.upper i) (D.lower j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact west ((D.upper_x i).le.trans ((D.pq _).trans (D.qm (show i.succ ≤ j.castSucc from h))))
  · rcases D.sign i with ⟨_,y⟩|⟨x,_⟩
    · exact rev (south ((D.lower_y i).le.trans y))
    · exact west ((D.upper_x i).le.trans x)
  · exact rev (south ((D.lower_y j).le.trans
      ((D.zw _).trans (D.wm (show j.succ ≤ i.castSucc from h)))))

theorem grid_apart : ∀ u v, u ≠ v → Apart (D.grid u) (D.grid v) := by
  rintro (k|i|i) (m|j|j) ne
  · rcases lt_trichotomy k m with h|rfl|h
    · exact D.central_lt k m h
    · exact (ne rfl).elim
    · exact rev (D.central_lt m k h)
  · exact D.central_upper k j
  · exact D.central_lower k j
  · exact rev (D.central_upper m i)
  · rcases lt_trichotomy i j with h|rfl|h
    · exact west ((D.upper_x i).le.trans (D.pm (show i.succ ≤ j.castSucc from h)))
    · exact (ne rfl).elim
    · exact rev (west ((D.upper_x j).le.trans (D.pm (show j.succ ≤ i.castSucc from h))))
  · exact D.upper_lower i j
  · exact rev (D.central_lower m i)
  · exact rev (D.upper_lower j i)
  · rcases lt_trichotomy i j with h|rfl|h
    · exact west ((D.lower_x i).le.trans (D.qm (show i.succ ≤ j.castSucc from h)))
    · exact (ne rfl).elim
    · exact rev (west ((D.lower_x j).le.trans (D.qm (show j.succ ≤ i.castSucc from h))))

private theorem central_gap (k : Fin (l+1)) (i : Fin l) :
    Apart (D.central k) (D.gap i) := by
  rcases D.sign i with ⟨x,_⟩|⟨_,y⟩
  · rcases before_or_after k i with h|h
    · exact west ((D.central_x k).le.trans ((D.qm h).trans (le_min x le_rfl)))
    · exact rev (west ((D.gap_x i).le.trans ((max_le le_rfl x).trans (D.pm h))))
  · rcases before_or_after k i with h|h
    · exact south ((D.central_y k).le.trans ((D.wm h).trans (le_min y le_rfl)))
    · exact rev (south ((D.gap_y i).le.trans ((max_le le_rfl y).trans (D.zm h))))

private theorem upper_gap (i j : Fin l) : Apart (D.upper i) (D.gap j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact west ((D.upper_x i).le.trans
      ((D.pm (show i.succ ≤ j.castSucc from h)).trans (D.gap_left j)))
  · rcases D.sign i with ⟨_,y⟩|⟨x,_⟩
    · exact rev (south ((D.gap_y i).le.trans (max_le y le_rfl)))
    · exact west ((D.upper_x i).le.trans (le_min le_rfl x))
  · exact rev (south ((D.gap_y_bound j).trans (D.wm (show j.succ ≤ i.castSucc from h))))

private theorem lower_gap (i j : Fin l) : Apart (D.lower i) (D.gap j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact south ((D.lower_y i).le.trans
      ((D.zm (show i.succ ≤ j.castSucc from h)).trans (D.gap_bottom j)))
  · rcases D.sign i with ⟨_,y⟩|⟨x,_⟩
    · exact south ((D.lower_y i).le.trans (le_min le_rfl y))
    · exact rev (west ((D.gap_x i).le.trans (max_le x le_rfl)))
  · exact rev (west ((D.gap_x_bound j).trans (D.qm (show j.succ ≤ i.castSucc from h))))

private theorem grid_gap (u : Grid l) (j : Fin l) : Apart (D.grid u) (D.gap j) := by
  rcases u with k|i|i
  · exact D.central_gap k j
  · exact D.upper_gap i j
  · exact D.lower_gap i j

/- All earlier gaps end by both upper coordinates of the previous central
grid. The later gap starts at one of those coordinates. -/
private theorem gap_lt (i j : Fin l) (lt : i < j) : Apart (D.gap i) (D.gap j) := by
  have h : i.succ ≤ j.castSucc := lt
  rcases D.sign j with ⟨x,_⟩|⟨_,y⟩
  · exact west ((D.gap_x_bound i).trans ((D.qm h).trans (le_min x le_rfl)))
  · exact south ((D.gap_y_bound i).trans ((D.wm h).trans (le_min y le_rfl)))

/-- Any two distinct indexed pieces have disjoint interiors. -/
theorem apart : ∀ u v, u ≠ v → Apart (D.piece u) (D.piece v) := by
  rintro (u|i) (v|j) ne
  · exact D.grid_apart u v (fun e => ne (congrArg Sum.inl e))
  · exact D.grid_gap u j
  · exact rev (D.grid_gap v i)
  · rcases lt_trichotomy i j with h|rfl|h
    · exact D.gap_lt i j h
    · exact (ne rfl).elim
    · exact rev (D.gap_lt j i h)

/-- The two signed differences have equal signs or a zero factor.
Their product equals the area charged for this gap. -/
theorem gap_area (i : Fin l) :
    (area (D.gap i) : ℤ) = ((D.p i.succ : ℤ) - D.q i.castSucc) *
      ((D.w i.castSucc : ℤ) - D.z i.succ) := by
  simp only [area, gap, Nat.cast_mul]
  rcases D.sign i with ⟨x,y⟩|⟨x,y⟩
  · simp only [max_eq_left x, min_eq_right x, max_eq_right y, min_eq_left y,
      Nat.cast_sub x, Nat.cast_sub y]
  · simp only [max_eq_right x, min_eq_left x, max_eq_left y, min_eq_right y,
      Nat.cast_sub x, Nat.cast_sub y]
    ring

/- The swept area just before placing a central grid is the area of
a full-height prefix and a rectangle below that grid. -/
private def swept (k : Fin (l+1)) := D.p k * H + (D.q k - D.p k) * D.z k

private theorem step_area (i : Fin l) :
    D.swept i.castSucc + area (D.central i.castSucc) + area (D.upper i) +
      area (D.lower i) + area (D.gap i) = D.swept i.succ := by
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, D.gap_area]
  simp only [swept, area, central, upper, lower, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (D.pq i.castSucc), Nat.cast_sub (D.pq i.succ),
    Nat.cast_sub (D.zw i.castSucc), Nat.cast_sub (D.pm (edge_le i)),
    Nat.cast_sub (D.qm (edge_le i)), Nat.cast_sub (D.w_bound i.castSucc)]
  ring

/-- The grid areas and unsigned gap areas together exhaust the board. -/
theorem partition_area :
    (∑ u, area (D.grid u)) + (∑ i, area (D.gap i)) = W * H := by
  have step : (∑ i : Fin l, (D.swept i.castSucc + area (D.central i.castSucc) +
      area (D.upper i) + area (D.lower i) + area (D.gap i))) =
      ∑ i : Fin l, D.swept i.succ :=
    sum_congr rfl fun i _ => D.step_area i
  simp only [sum_add_distrib] at step
  have tel := (Fin.sum_univ_castSucc D.swept).symm.trans (Fin.sum_univ_succ D.swept)
  have start : D.swept 0 = 0 := by simp [swept, D.p_zero, D.z_zero]
  have finish : D.swept (Fin.last l) + area (D.central (Fin.last l)) = W*H := by
    apply Nat.cast_injective (R := ℤ)
    simp only [swept, area, central, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (D.pq (Fin.last l)), Nat.cast_sub (D.zw (Fin.last l))]
    rw [D.q_last, D.w_last]
    ring
  simp only [grid, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_castSucc (fun k => area (D.central k))]
  omega

/-- The half-open unit-cell sets partition the board, with no omitted cell. -/
theorem cells :
    univ.biUnion (fun u => (D.piece u).cells) = (board W H).cells := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hv
    have h := D.within u
    simp only [Box.cells, Box.xs, Box.ys, mem_product, axis_mem, board, Within] at h hu ⊢
    omega
  · have dis : ∀ u ∈ (univ : Finset (Piece l)), ∀ v ∈ (univ : Finset (Piece l)),
        u ≠ v → Disjoint (D.piece u).cells (D.piece v).cells := by
      intro u _ v _ ne
      have h := D.apart u v ne
      rw [disjoint_left]
      intro x hx hy
      simp only [Box.cells, Box.xs, Box.ys, mem_product, axis_mem, Apart] at h hx hy
      omega
    rw [card_biUnion (by intro u hu v hv h; exact dis u hu v hv h)]
    simp only [Box.size, board]
    rw [Fintype.sum_sum_type]
    exact D.partition_area.ge

/-- Divisibilities in the orientation with upper and lower tiles of size
`a × b`. The central tiles have size `b × a`. -/
structure Divisibility (a b : ℕ) : Prop where
  p : ∀ k, a ∣ D.p k
  q : ∀ k, a ∣ W - D.q k
  x : ∀ k, b ∣ D.q k - D.p k
  z : ∀ k, b ∣ D.z k
  w : ∀ k, b ∣ H - D.w k
  y : ∀ k, a ∣ D.w k - D.z k

private theorem oriented (h : D.Divisibility a b) : ∀ u, Aligned a b (D.grid u) := by
  rintro (k|i|i)
  · exact Or.inr ⟨h.x k, h.y k⟩
  · exact Or.inl ⟨Nat.dvd_sub (h.p i.succ) (h.p i.castSucc), h.w i.castSucc⟩
  · have x := Nat.dvd_sub (h.q i.castSucc) (h.q i.succ)
    have endpt := D.q_bound i.succ
    rw [show W - D.q i.castSucc - (W - D.q i.succ) = D.q i.succ - D.q i.castSucc by
      omega] at x
    exact Or.inl ⟨x, h.z i.succ⟩

theorem aligned (h : D.Divisibility a b ∨ D.Divisibility b a) (u : Grid l) :
    Aligned a b (D.grid u) := by
  rcases h with h|h
  · exact D.oriented h u
  · rcases D.oriented h u with t|t
    · exact Or.inr t
    · exact Or.inl t

/-- Leaving every gap empty gives a certificate using at most `3*l+1` grids. -/
theorem certificate (h : D.Divisibility a b ∨ D.Divisibility b a) :
    Cert W H a b (3*l+1) (W*H - ∑ i, area (D.gap i)) := by
  exact ⟨Grid l, inferInstance, D.grid, (grid_count l).le, D.aligned h,
    fun u => D.within (.inl u), D.grid_apart, Nat.sub_le_iff_le_add.mpr D.partition_area.ge⟩

/-- Packing the grids alone, with arbitrary truncation to a requested count. -/
theorem pack (h : D.Divisibility a b ∨ D.Divisibility b a) (ha : 0 < a) (hb : 0 < b)
    (budget : n*(a*b) + (∑ i, area (D.gap i)) ≤ W*H) : RealPacks W H a b n :=
  ((D.certificate h).weaken le_rfl (Nat.le_sub_of_add_le budget)).sound ha hb

end Layout

/- A finite indexed version of assembly keeps the sum of the grid bounds.
Each child certificate is translated by its containing box's origin. -/
private theorem assemble {I : Type} [Fintype I] (r : I → Box)
    (inside : ∀ i, Within W H (r i))
    (separated : ∀ i j, i ≠ j → Apart (r i) (r j))
    (k v : I → ℕ) (children : ∀ i, Cert (r i).w (r i).h a b (k i) (v i)) :
    Cert W H a b (∑ i, k i) (∑ i, v i) := by
  classical
  unfold Cert at children
  choose J inst p count aligned fit sep vol using children
  letI : ∀ i, Fintype (J i) := inst
  let q (t : Sigma J) : Box :=
    ⟨(r t.1).x + (p t.1 t.2).x, (r t.1).y + (p t.1 t.2).y,
     (p t.1 t.2).w, (p t.1 t.2).h⟩
  refine ⟨Sigma J, inferInstance, q, ?_, fun t => aligned t.1 t.2, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    exact sum_le_sum fun i _ => count i
  · rintro ⟨i,j⟩
    have outer := inside i
    have inner := fit i j
    simp only [Within, q] at outer inner ⊢
    omega
  · rintro ⟨i,j⟩ ⟨m,t⟩ ne
    by_cases eq : i = m
    · subst m
      have h := sep i j t (fun e => ne (by rw [e]))
      simp only [q, Apart] at h ⊢
      omega
    · have h := separated i m eq
      have left := fit i j
      have right := fit m t
      simp only [q, Apart, Within] at h left right ⊢
      omega
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => vol i

private theorem tile_cert (p : RealPacks W H a b n) : Cert W H a b n (n*(a*b)) := by
  obtain ⟨w,h,x,y,orient,fit,apart⟩ := real_iff_nat.mp p
  let r (i : Fin n) : Box := ⟨x i,y i,w i,h i⟩
  refine ⟨Fin n, inferInstance, r, (Fintype.card_fin n).le, ?_, fit, apart, ?_⟩
  · intro i
    rcases orient i with ⟨hw,hh⟩|⟨hw,hh⟩
    · exact Or.inl ⟨by simp [r,hw],by simp [r,hh]⟩
    · exact Or.inr ⟨by simp [r,hw],by simp [r,hh]⟩
  · have areas (i : Fin n) : (r i).w * (r i).h = a*b := by
      rcases orient i with ⟨hw,hh⟩|⟨hw,hh⟩ <;> simp [r,hw,hh,Nat.mul_comm]
    simp [areas]

namespace Layout

variable (D : Layout W H l)

/-- A gap may contain any certified layout in the original tile dimensions.
The parent needs only the local bounds on grid count and covered area. -/
theorem fill_certificate (h : D.Divisibility a b ∨ D.Divisibility b a) (k v : Fin l → ℕ)
    (child : ∀ i, Cert (D.gap i).w (D.gap i).h a b (k i) (v i)) :
    Cert W H a b (3*l+1 + ∑ i, k i) (W*H - (∑ i, area (D.gap i)) + ∑ i, v i) := by
  let count : Piece l → ℕ := Sum.elim (fun _ => 1) k
  let volume : Piece l → ℕ := Sum.elim (fun u => area (D.grid u)) v
  have parts : ∀ u, Cert (D.piece u).w (D.piece u).h a b (count u) (volume u) := by
    rintro (u|i)
    · exact one ⟨0,0,(D.grid u).w,(D.grid u).h⟩ (D.aligned h u)
        (by simp [Within,piece])
    · exact child i
  have result := assemble D.piece D.within D.apart count volume parts
  have cnt : (∑ u, count u) = 3*l+1 + ∑ i, k i := by
    rw [Fintype.sum_sum_type]
    simp only [count, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, grid_count,
      smul_eq_mul, mul_one]
  have vol : (∑ u, volume u) = W*H - (∑ i, area (D.gap i)) + ∑ i, v i := by
    rw [Fintype.sum_sum_type, ← D.partition_area, Nat.add_sub_cancel]
    rfl
  rwa [cnt,vol] at result

/-- Soundness with arbitrary packings in the gaps. The budget charges the
area of each gap minus the area covered by its own packing. -/
theorem fill (h : D.Divisibility a b ∨ D.Divisibility b a) (ha : 0 < a) (hb : 0 < b)
    (m : Fin l → ℕ) (child : ∀ i, RealPacks (D.gap i).w (D.gap i).h a b (m i))
    (budget : n*(a*b) + (∑ i, area (D.gap i)) ≤ W*H + (∑ i, m i)*(a*b)) :
    RealPacks W H a b n := by
  have c := D.fill_certificate h m (fun i => m i * (a*b)) (fun i => tile_cert (child i))
  rw [← sum_mul] at c
  have enough : n*(a*b) ≤ W*H - (∑ i, area (D.gap i)) + (∑ i, m i)*(a*b) := by omega
  exact (c.weaken le_rfl enough).sound ha hb

end Layout

/-- Finite recursive certificates. Each node chooses its own orientation.
Children need no extra strict-size test for soundness because this inductive
type already requires a finite derivation. -/
inductive Tree (a b : ℕ) : ℕ → ℕ → ℕ → Prop
  | empty {W H} : Tree a b W H 0
  | flat {W H n} (ok : Aligned a b ⟨0,0,W,H⟩) (enough : n*(a*b) ≤ W*H) :
      Tree a b W H n
  | chain {W H l n} (D : Layout W H l) (h : D.Divisibility a b ∨ D.Divisibility b a)
      (m : Fin l → ℕ) (child : ∀ i, Tree a b (D.gap i).w (D.gap i).h (m i))
      (budget : n*(a*b) + (∑ i, area (D.gap i)) ≤ W*H + (∑ i, m i)*(a*b)) :
      Tree a b W H n

theorem Tree.sound (ha : 0 < a) (hb : 0 < b) (t : Tree a b W H n) :
    RealPacks W H a b n := by
  induction t with
  | empty =>
    apply real_iff_nat.mpr
    exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | @flat W H n ok enough =>
    have c : Cert W H a b 1 (W*H) := one ⟨0,0,W,H⟩ ok (by simp [Within])
    exact (c.weaken le_rfl enough).sound ha hb
  | chain D h m _ budget ih => exact D.fill h ha hb m ih budget

namespace Layout

variable (D : Layout W H l)

/-- Transposition exchanges the horizontal and vertical pairs of arrays.
The two possible signs trade places. -/
def transpose : Layout H W l where
  p := D.z
  q := D.w
  z := D.p
  w := D.q
  p_zero := D.z_zero
  z_zero := D.p_zero
  q_last := D.w_last
  w_last := D.q_last
  pm := D.zm
  qm := D.wm
  zm := D.pm
  wm := D.qm
  pq := D.zw
  zw := D.pq
  sign := by
    intro i
    rcases D.sign i with h|h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩

theorem transpose_div (h : D.Divisibility a b) : D.transpose.Divisibility b a :=
  ⟨h.z,h.w,h.y,h.p,h.q,h.x⟩

theorem transpose_central (k : Fin (l+1)) :
    D.transpose.central k = Grids.turn (D.central k) := rfl

theorem transpose_gap (i : Fin l) : D.transpose.gap i = Grids.turn (D.gap i) := rfl

private theorem cross {f : Fin (l+1) → ℕ} {u : ℕ} (low : f 0 ≤ u) :
    ∀ k, u < f k → ∃ i : Fin l, i.succ ≤ k ∧ f i.castSucc ≤ u ∧ u < f i.succ := by
  intro k
  induction k using Fin.induction with
  | zero => exact fun hi => (not_lt_of_ge low hi).elim
  | succ j ih =>
    intro hi
    by_cases h : f j.castSucc ≤ u
    · exact ⟨j,le_rfl,h,hi⟩
    obtain ⟨i,e,x,y⟩ := ih (lt_of_not_ge h)
    exact ⟨i,e.trans (edge_le j),x,y⟩

private theorem mem_upper (x y : ℕ) (i : Fin l) :
    (x,y) ∈ (D.upper i).cells ↔
      (D.p i.castSucc ≤ x ∧ x < D.p i.succ) ∧ (D.w i.castSucc ≤ y ∧ y < H) := by
  simp only [Box.cells, Box.xs, Box.ys, mem_product, axis_mem, upper,
    Nat.add_sub_of_le (D.pm (edge_le i)), Nat.add_sub_of_le (D.w_bound i.castSucc)]

private theorem mem_lower (x y : ℕ) (i : Fin l) :
    (x,y) ∈ (D.lower i).cells ↔
      (D.q i.castSucc ≤ x ∧ x < D.q i.succ) ∧ y < D.z i.succ := by
  simp only [Box.cells, Box.xs, Box.ys, mem_product, axis_mem, lower,
    Nat.add_sub_of_le (D.qm (edge_le i)), Nat.zero_le, Nat.zero_add, true_and]

/-- Individual strips can change after transposition. The entire upper
union becomes exactly the lower union of the transposed layout. -/
theorem transpose_upper (x y : ℕ) :
    (∃ i, (x,y) ∈ (D.upper i).cells) ↔ (∃ j, (y,x) ∈ (D.transpose.lower j).cells) := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨⟨_,hx⟩,hy,hyH⟩ := (D.mem_upper x y i).mp hi
    have lo : D.w 0 ≤ y := (D.wm (Fin.zero_le _)).trans hy
    have last : y < D.w (Fin.last l) := by rwa [D.w_last]
    obtain ⟨j,_,u,v⟩ := cross (f := D.w) lo _ last
    have ord : i.succ ≤ j.succ := by
      rcases before_or_after i.castSucc j with h|h
      · exact Nat.succ_le_succ (show i.val ≤ j.val from h)
      · exact (not_lt_of_ge ((D.wm h).trans hy) v).elim
    exact ⟨j,(D.transpose.mem_lower y x j).mpr ⟨⟨u,v⟩,hx.trans_le (D.pm ord)⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨⟨hy,hy'⟩,hx⟩ := (D.transpose.mem_lower y x i).mp hi
    have lo : D.p 0 ≤ x := D.p_zero.le.trans (Nat.zero_le _)
    obtain ⟨j,h,u,v⟩ := cross (f := D.p) lo i.succ hx
    have ord : j.castSucc ≤ i.castSucc := Nat.le_of_succ_le_succ h
    exact ⟨j,(D.mem_upper x y j).mpr
      ⟨⟨u,v⟩,(D.wm ord).trans hy,hy'.trans_le (D.w_bound i.succ)⟩⟩

theorem transpose_lower (x y : ℕ) :
    (∃ i, (x,y) ∈ (D.lower i).cells) ↔ (∃ j, (y,x) ∈ (D.transpose.upper j).cells) :=
  (D.transpose.transpose_upper y x).symm

end Layout

/-- Transposing all nodes preserves the certified count. -/
theorem Tree.transpose (t : Tree a b W H n) : Tree a b H W n := by
  induction t with
  | empty => exact Tree.empty
  | @flat W H n ok enough =>
    refine Tree.flat ?_ ?_
    · rcases ok with ⟨x,y⟩|⟨x,y⟩
      · exact Or.inr ⟨y,x⟩
      · exact Or.inl ⟨y,x⟩
    · rwa [Nat.mul_comm H W]
  | @chain W H l n D h m _ budget ih =>
    refine Tree.chain D.transpose ?_ m ih ?_
    · rcases h with h|h
      · exact Or.inr (D.transpose_div h)
      · exact Or.inl (D.transpose_div h)
    · have areas (i) : area (D.transpose.gap i) = area (D.gap i) := Nat.mul_comm _ _
      rw [Nat.mul_comm H W]
      simpa only [areas] using budget

/- Two concrete checks exercise both signs, child fillings and the
backward-step example from the mixed-vacancies paper. -/
namespace Examples

private def three (x y z : ℕ) (i : Fin 3) : ℕ :=
  if i.val = 0 then x else if i.val = 1 then y else z

private theorem increasing {x y z : ℕ} (xy : x ≤ y) (yz : y ≤ z) :
    Monotone (three x y z) := by
  intro i j h
  change i.val ≤ j.val at h
  unfold three
  split_ifs <;> omega

private def mixed : Layout 16 18 2 where
  p := three 0 8 10
  q := three 6 14 16
  z := three 0 3 12
  w := three 6 9 18
  p_zero := rfl
  z_zero := rfl
  q_last := rfl
  w_last := rfl
  pm := increasing (by decide) (by decide)
  qm := increasing (by decide) (by decide)
  zm := increasing (by decide) (by decide)
  wm := increasing (by decide) (by decide)
  pq := by decide
  zw := by decide
  sign := by decide

/-- The first gap has signed sizes (2,3) and the second has (-4,-3).
Filling them with one and two tiles respectively gives a perfect packing. -/
theorem both_signs : RealPacks 16 18 2 3 48 := by
  have h : mixed.Divisibility 2 3 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  apply Tree.sound (by decide) (by decide)
  refine Tree.chain mixed (Or.inl h) (fun i => i.val+1) ?_ ?_
  · have ok : ∀ i : Fin 2, (2 ∣ (mixed.gap i).w ∧ 3 ∣ (mixed.gap i).h) ∧
        (i.val+1)*(2*3) ≤ (mixed.gap i).w*(mixed.gap i).h := by decide
    exact fun i => Tree.flat (Or.inl (ok i).1) (ok i).2
  · simp only [Fin.sum_univ_two]
    decide

private def backward : Layout 992 1634 2 where
  p := three 0 336 672
  q := three 320 656 992
  z := three 0 544 1088
  w := three 546 1090 1634
  p_zero := rfl
  z_zero := rfl
  q_last := rfl
  w_last := rfl
  pm := increasing (by decide) (by decide)
  qm := increasing (by decide) (by decide)
  zm := increasing (by decide) (by decide)
  wm := increasing (by decide) (by decide)
  pq := by decide
  zw := by decide
  sign := by decide

/-- Seven grids leave two 16 by 2 gaps. One extra grid caps the board. -/
theorem backward_2598 : RealPacks 992 1760 21 32 2598 := by
  have h : backward.Divisibility 21 32 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have cap : Cert 992 126 21 32 1 (992*126) :=
    one ⟨0,0,992,126⟩ (Or.inr ⟨by decide,by decide⟩) (by simp [Within])
  have enough : 2598*(21*32) ≤ 992*1634 - (∑ i, area (backward.gap i)) + 992*126 := by
    rw [Fin.sum_univ_two]
    decide
  exact (((backward.certificate (Or.inl h)).above cap).weaken le_rfl enough).sound
    (by decide) (by decide)

end Examples

#print axioms local_test
#print axioms sign_iff
#print axioms Layout.gap_area
#print axioms Layout.within
#print axioms Layout.apart
#print axioms Layout.partition_area
#print axioms Layout.cells
#print axioms Layout.certificate
#print axioms Layout.fill_certificate
#print axioms Layout.pack
#print axioms Layout.fill
#print axioms Tree.sound

#print axioms Layout.transpose_central
#print axioms Layout.transpose_gap
#print axioms Layout.transpose_upper
#print axioms Layout.transpose_lower
#print axioms Tree.transpose

#print axioms Examples.both_signs
#print axioms Examples.backward_2598

end PalletLoading.Chains
