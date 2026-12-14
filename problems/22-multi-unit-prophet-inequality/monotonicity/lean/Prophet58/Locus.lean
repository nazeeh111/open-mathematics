import Prophet58.Trial

/-!
A normalized separator and its first flat point. The matrix used for
contacts is the Bellman matrix of the final integrated quantile.
-/

namespace Prophet58.Threshold
noncomputable section
open Set

structure Maximizer (k m : ℕ) where
  f : ℝ → ℝ
  cont : Continuous f
  mono : Monotone f
  nn : 0 ≤ f 0
  concave : ∀ x y z, x+z=2*y → f x + f z ≤ 2*f y
  root : matrix f k (m+1) = 1
  gap : 1 < supply k m f
  certificate : ∀ (g : ℝ → ℝ) (T : Table), Continuous g → Under k (m+1) T g →
    supply k m g ≤ supply k m f * T k (m+1)
  p : ℝ
  pos : 0 < p
  cap : p ≤ 1
  start : f p = f 1
  first : ∀ q ∈ unit, f q = f 1 → p ≤ q

variable {k m j b : ℕ} {D : Table} {f : ℝ → ℝ} {a q : ℝ}

theorem affine_line (D : Table) (j b : ℕ) {x y z : ℝ} (h : x+z=2*y) :
    cell D j b x + cell D j b z = 2*cell D j b y := by
  cases b with
  | zero => simp only [cell]; ring
  | succ b =>
    unfold cell
    simp only [mix]
    linarith only [congrArg (fun w => w*D j b) h,
      congrArg (fun w => w*prev D j (b+1)) h]

theorem roof_mid (k M : ℕ) (D : Table) (x y z : ℝ) (h : x+z=2*y) :
    roof k M D x + roof k M D z ≤ 2*roof k M D y := by
  obtain ⟨i,hi,j,hj,e⟩ := roof_eq k M D y
  rw [e,← affine_line D i j h]
  exact add_le_add (roof_le D hi hj x) (roof_le D hi hj z)

theorem flat_root (hf : Continuous f) (hm : ∀ q ∈ unit, f q ≤ f 0) (h0 : 0 < f 0) (i j : ℕ) :
    dp f i (j+1) = i*f 0 := by
  induction i generalizing j with
  | zero => simp [time_zero]
  | succ i ih =>
    · have hq : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
      have hs := slot_mono hf hq h0 i j
      have lo := lower hf i j hq
      have hi : dp f (i+1) (j+1) ≤ f 0 + dp f i (j+1) := by
        obtain ⟨q,h,he,_⟩ := attains hf (dp f i j) (dp f i (j+1))
        rw [dp,he,reward]
        apply add_le_add (hm q h)
        unfold mix
        linarith only [mul_le_mul_of_nonneg_left hs h.1]
      simp only [mix,zero_mul,sub_zero,one_mul,zero_add] at lo
      rw [le_antisymm hi lo,ih,Nat.cast_succ]
      ring

theorem maximizer (k m : ℕ) : Nonempty (Maximizer k m) := by
  obtain ⟨D,opt⟩ := optimum k m
  let g := roof k (m+1) D
  let f := roof k (m+1) (matrix g)
  have cg : Continuous g := roof_fixed _ _ _
  have cf : Continuous f := roof_fixed _ _ _
  obtain ⟨a,ha,hu⟩ := supply_pos_at opt.positive cg
  have lo : supply k m g ≤ supply k m f :=
    supply_mono k m cg cf (fun _ hq => (supports cg k (m+1)).le hq)
  have e : supply k m f = value k m D := by
    refine le_antisymm ?_ lo
    have h := opt.arbitrary cf (roof_under k (m+1) (matrix g))
    rw [show matrix g k (m+1)=1 from opt.dp_root,mul_one] at h
    exact h
  have mid : matrix f k (m+1) = 1 := by
    have ht := (roof_under k (m+1) (matrix g)).dominates cf le_rfl le_rfl
    have h := opt.arbitrary cf (supports cf k (m+1))
    rw [e] at h
    exact le_antisymm (ht.trans_eq opt.dp_root)
      (le_of_mul_le_mul_left (by rw [mul_one]; exact h) opt.positive)
  have mo : Monotone f := by
    intro x y hxy
    obtain ⟨i,hi,b,hb,u⟩ := roof_eq k (m+1) (matrix g) y
    refine (roof_le (matrix g) hi hb x).trans (le_trans ?_ u.ge)
    cases b with
    | zero => simp [cell]
    | succ b =>
      rw [cell_matrix,cell_matrix]
      exact line_inc cg ha hu _ _ hxy
  have h0 : 0 ≤ f 0 := by
    obtain ⟨i,_,b,_,u⟩ := roof_eq k (m+1) (matrix g) 0
    apply le_trans _ u.ge
    cases b with
    | zero =>
      rw [cell,matrix]
      exact div_nonneg (nonnegative cg ha hu _ _) (by positivity)
    | succ b =>
      rw [cell_matrix]
      exact line_nn cg ha hu _ _ le_rfl
  have high : 1 < supply k m f := by rw [e]; exact opt.strict
  have h1 : f 0 < f 1 := by
    by_contra! hn
    have ha : ∀ q ∈ unit, f q ≤ f 0 := fun _ h => (mo h.2).trans hn
    have hf0 : 0 < f 0 := by
      obtain ⟨r,hr,v⟩ := supply_pos_at (zero_lt_one.trans high) cf
      exact v.trans_le (ha _ hr)
    have h := supply_mono k m cf continuous_const ha
    rw [supply_const] at h
    rw [matrix,flat_root cf ha hf0] at mid
    push_cast at mid
    linarith only [high,h,mid]
  obtain ⟨p,hp,hp0,ep,least⟩ := cut_exists cf (a := 1) ⟨zero_le_one,le_rfl⟩ h1
  refine ⟨⟨f,cf,mo,h0,roof_mid _ _ _,mid,high,?_,p,hp0,hp.2,ep,least⟩⟩
  intro r T hr h
  rw [e]
  exact opt.arbitrary hr h

namespace Maximizer
variable (A : Maximizer k m)

theorem fee_pos : 0 < supply k m A.f := zero_lt_one.trans A.gap

theorem strict : A.f 0 < A.f 1 := by
  exact (A.mono zero_le_one).lt_of_ne (by
    intro he
    exact (not_le.mpr A.pos) (A.first _ ⟨le_rfl,zero_le_one⟩ he))

theorem zero_cell {q : ℝ} (hq : q ∈ unit) (h : cell (matrix A.f) j 0 q = A.f q) :
    A.p ≤ q := by
  apply A.first _ hq
  exact h.symm.trans (forced_cell A.cont (a := 1) ⟨zero_le_one,le_rfl⟩
    (fun _ ht => A.mono ht.2) j q)

theorem positive_cell {q : ℝ} (hq : q ∈ unit)
    (h : cell (matrix A.f) j (b+1) q = A.f q) : q ≤ A.p := by
  rw [cell_matrix] at h
  apply contact_cut A.cont (a := A.p) ⟨A.pos.le,A.cap⟩ _ _ _ (by omega) hq h
  · rw [A.start]; exact A.nn.trans_lt A.strict
  · intro t ht
    rw [A.start]
    exact A.mono ht.2
  · rw [A.start]; exact A.strict

end Maximizer
end
end Prophet58.Threshold
