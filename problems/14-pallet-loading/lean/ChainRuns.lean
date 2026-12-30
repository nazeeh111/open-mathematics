import ChainSound

/-!
# Multiplicities in a chain of grids

A run carries a signed move, a binary count and an optional child index.
The two costs, gap area and child capacity are weighted sums over runs.
The largest endpoint charge on either axis is taken only once.

The long list of occurrences is used solely in the correctness proof.
Sorting carries each run's own child choice, even when two equal moves
have different fillings.
-/
namespace PalletLoading.ChainRuns
open ChainOrder Chains

structure Run where
  move : Move
  copies : ℕ := 1
  child : Option ℕ := none
  deriving Repr

/-- Add a quantity once per occurrence by multiplying once per run. -/
def total (rs : List Run) (v : Run → ℕ) : ℕ :=
  (rs.map fun r => r.copies * v r).sum

/-- On a wall of residual length `L`, charge all adjusted increments and
one maximum. The remaining length must be divisible by `k`. -/
def wallOK (k L : ℕ) (key : Move → ℤ) (rs : List Run) : Bool :=
  let used := total rs (fun r => (adjusted k (key r.move)).toNat)
  let high := peak (rs.map fun r => charge k (key r.move))
  decide (used + k * high ≤ L ∧ (L - used) % k = 0)

def budgetsOK (a b R T : ℕ) (rs : List Run) : Bool :=
  wallOK b R Prod.fst rs && wallOK a T Prod.snd rs

/-- A mathematical list for comparing compressed and individual moves. -/
noncomputable def occurrences (rs : List Run) : List Run :=
  rs.flatMap fun r => List.replicate r.copies r

variable {a b f d R T k L n : ℕ} {rs : List Run}

theorem total_eq (rs : List Run) (v : Run → ℕ) :
    ((occurrences rs).map v).sum = total rs v := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [occurrences, total, List.flatMap_cons, List.map_append,
      List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem source {r : Run} (h : r ∈ occurrences rs) : r ∈ rs := by
  obtain ⟨s, hs, hs'⟩ := List.mem_flatMap.mp h
  exact (List.mem_replicate.mp hs').2.symm ▸ hs

private theorem high_copies (q : ℕ) (qs : List ℕ) {m : ℕ} (hm : 0 < m) :
    peak (List.replicate m q ++ qs) = max q (peak qs) := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, peak]
    cases m with
    | zero => rfl
    | succ m =>
      rw [ih (by omega)]
      omega

theorem high_eq (pos : ∀ r ∈ rs, 0 < r.copies) (v : Run → ℕ) :
    peak ((occurrences rs).map v) = peak (rs.map v) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [occurrences, List.flatMap_cons, List.map_append, List.map_replicate,
      List.map_cons, peak] at ih ⊢
    rw [high_copies (v r) _ (pos r (by simp)), ih (fun x hx => pos x (by simp [hx]))]

private theorem adjusted_sum (hk : 0 < k) (key : Move → ℤ) (rs : List Run) :
    ((((occurrences rs).map Run.move).map key).map (adjusted k)).sum =
      (total rs (fun r => (adjusted k (key r.move)).toNat) : ℤ) := by
  rw [← total_eq, Nat.cast_list_sum]
  simp only [List.map_map, Function.comp_def, Int.toNat_of_nonneg (adjusted_nonneg hk _)]

private theorem quotient_test (hk : 0 < k) (used high L : ℕ) :
    used + k * high ≤ L ∧ (L - used) % k = 0 ↔
      ∃ m : ℕ, high ≤ m ∧ (L : ℤ) = used + (k : ℤ) * m := by
  constructor
  · rintro ⟨bound, res⟩
    have e := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero res)
    refine ⟨(L-used)/k, Nat.le_of_mul_le_mul_left (e.symm ▸
      Nat.le_sub_of_add_le' bound) hk, ?_⟩
    rw [← Int.natCast_mul, e]
    omega
  · rintro ⟨m, hm, e⟩
    rw [← Int.natCast_mul] at e
    have lo := Nat.mul_le_mul_left k hm
    refine ⟨by omega, Nat.mod_eq_zero_of_dvd ⟨m, by omega⟩⟩

/-- The compressed scalar check is equivalent to the original budget. -/
theorem wallOK_iff (hk : 0 < k) (pos : ∀ r ∈ rs, 0 < r.copies) (key : Move → ℤ) :
    wallOK k L key rs = true ↔ Budget k L (((occurrences rs).map Run.move).map key) := by
  unfold wallOK Budget
  simp only [decide_eq_true_eq, quotient_test hk, adjusted_sum hk]
  simp only [List.map_map, Function.comp_def, high_eq pos]

theorem budgetsOK_iff (ha : 0 < a) (hb : 0 < b) (pos : ∀ r ∈ rs, 0 < r.copies) :
    budgetsOK a b R T rs = true ↔ Budgets a b R T ((occurrences rs).map Run.move) := by
  rw [budgetsOK, Bool.and_eq_true, wallOK_iff hb pos, wallOK_iff ha pos]
  rfl

private theorem sign_occurrences (h : ∀ r ∈ rs, Sign a b f d r.move) :
    ∀ x ∈ (occurrences rs).map Run.move, Sign a b f d x :=
  List.forall_mem_map.mpr fun r hr => h r (source hr)

/-- With positive multiplicities and compatible signs, the two compressed
budgets decide whether some ordering meets both sets of endpoint constraints. -/
theorem exists_order_iff (ha : 0 < a) (hb : 0 < b) (pos : ∀ r ∈ rs, 0 < r.copies)
    (h : ∀ r ∈ rs, Sign a b f d r.move) :
    (∃ ys, ys.Perm ((occurrences rs).map Run.move) ∧ Realizable a b R T ys) ↔
      budgetsOK a b R T rs = true :=
  (ChainOrder.exists_order_iff ha hb (sign_occurrences h)).trans
    (budgetsOK_iff ha hb pos).symm

/-- The geometry remembers which recorded run supplies every gap. The
last field applies to any statistic, including the child count. -/
structure Arrangement (a b f d W H : ℕ) (rs : List Run) where
  length : ℕ
  layout : Layout W H length
  aligned : layout.Divisibility a b
  origin : Fin length → Run
  recorded : ∀ i, origin i ∈ rs
  represented : ∀ r ∈ rs, ∃ i, origin i = r
  dim : ∀ i, (layout.gap i).w = width a b f (origin i).move ∧
    (layout.gap i).h = height a b d (origin i).move
  weighted : ∀ c : Run → ℕ, (∑ i, c (origin i)) = total rs c

theorem Arrangement.gap_area {W H : ℕ} (A : Arrangement a b f d W H rs) :
    (∑ i, area (A.layout.gap i)) = total rs (fun r => fee a b f d r.move) := by
  rw [← A.weighted]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold area
  rw [(A.dim i).1, (A.dim i).2]
  rfl

/-- Sort the decorated occurrences. Projection forgets their child labels
and gives the canonical order of the scalar budget theorem. -/
theorem arrange (ha : 0 < a) (hb : 0 < b) (pos : ∀ r ∈ rs, 0 < r.copies)
    (h : ∀ r ∈ rs, Sign a b f d r.move) (ok : budgetsOK a b R T rs = true) :
    Nonempty (Arrangement a b f d (f*b+a*R) (d*a+b*T) rs) := by
  let ys := (occurrences rs).mergeSort (fun r s => before a b r.move s.move)
  have perm : ys.Perm (occurrences rs) := List.mergeSort_perm ..
  have proj : ys.map Run.move = canonical a b ((occurrences rs).map Run.move) :=
    List.map_mergeSort (fun _ _ _ _ => rfl)
  have coords := canonical_coordinates ha hb (sign_occurrences h)
    ((budgetsOK_iff ha hb pos).mp ok)
  rw [← proj] at coords
  obtain ⟨e⟩ := coords
  let ix : Fin (ys.map Run.move).length ≃ Fin ys.length := finCongr (List.length_map Run.move)
  refine ⟨⟨_, e.layout, e.div, fun i => ys[(ix i).val], ?_, ?_, ?_, ?_⟩⟩
  · exact fun i => source (perm.mem_iff.mp (List.getElem_mem (l := ys) (ix i).isLt))
  · intro r hr
    have seen : r ∈ ys := perm.mem_iff.mpr (List.mem_flatMap.mpr
      ⟨r, hr, List.mem_replicate.mpr ⟨(pos r hr).ne', rfl⟩⟩)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp seen
    obtain ⟨i,rfl⟩ := ix.surjective j
    exact ⟨i,hj⟩
  · intro i
    have dims := e.dim i
    rw [List.getElem_map] at dims
    exact dims
  · intro c
    exact (ix.sum_comp (fun i => c ys[i.val])).trans
      ((Fin.sum_univ_fun_getElem ys c).trans ((perm.map c).sum_eq.trans (total_eq _ _)))

/-- A direct soundness theorem on compressed input. No list of occurrences
or coordinate array occurs in the hypotheses or conclusion. -/
theorem pack_runs (ha : 0 < a) (hb : 0 < b) (pos : ∀ r ∈ rs, 0 < r.copies)
    (h : ∀ r ∈ rs, Sign a b f d r.move) (ok : budgetsOK a b R T rs = true)
    (count : Run → ℕ)
    (child : ∀ r ∈ rs, RealPacks (width a b f r.move) (height a b d r.move) a b (count r))
    (mass : n*(a*b) + total rs (fun r => fee a b f d r.move) ≤
      (f*b+a*R)*(d*a+b*T) + total rs count * (a*b)) :
    RealPacks (f*b+a*R) (d*a+b*T) a b n := by
  obtain ⟨A⟩ := arrange ha hb pos h ok
  refine A.layout.fill (Or.inl A.aligned) ha hb (fun i => count (A.origin i)) ?_ ?_
  · intro i
    rw [(A.dim i).1, (A.dim i).2]
    exact child _ (A.recorded i)
  · rwa [A.gap_area, A.weighted count]

#print axioms total_eq
#print axioms high_eq
#print axioms wallOK_iff
#print axioms budgetsOK_iff
#print axioms exists_order_iff
#print axioms arrange
#print axioms pack_runs

end PalletLoading.ChainRuns
