import Prophet58.BandFlow

/-!
The raw Bellman entries in the two lists describe one table. Every
cell of that table has a line in the partition, possibly shifted
down. This suffices for a lower bound on the dual objective.
-/
namespace Prophet58.Band
noncomputable section
set_option maxRecDepth 1800
open Threshold Set

variable {m p d n a b x y : ℕ} {xs ys ts : List Tile}

theorem match_cell {T U : Table} {i j : ℕ}
    (e : ∀ k, ∀ l ≤ i, T k l=U k l) (q : ℝ) :
    cell T j i q = cell U j i q := by
  cases i with
  | zero => rw [cell,cell,e _ _ le_rfl]
  | succ i =>
    cases j <;> simp only [cell,prev,e _ _ le_rfl,e _ _ (Nat.le_succ i)]

theorem materialize (h : Flow m p d n a b x y xs ys)
    (ax : ∀ v ∈ xs, v ∈ ts) (ay : ∀ v ∈ ys, v ∈ ts)
    (az : ending p d ∈ ts) :
    ∃ T : Table, T 0 n = real x ∧ T 1 n = real y ∧
      ∀ j ≤ 1, ∀ i ≤ n, ∀ q : ℝ, ∃ v ∈ ts, line v q ≤ cell T j i q := by
  refine Flow.induct (motive := fun n _ _ x y xs ys =>
    (∀ v ∈ xs, v ∈ ts) → (∀ v ∈ ys, v ∈ ts) →
    ∃ T : Table, T 0 n = real x ∧ T 1 n = real y ∧
      ∀ j ≤ 1, ∀ i ≤ n, ∀ q : ℝ, ∃ v ∈ ts, line v q ≤ cell T j i q)
    ?_ ?_ h ax ay
  · intro a b hp hd t _ _
    refine ⟨fun j _ => if j=0 then real d else 2*real d,rfl,?_,?_⟩
    · simp only [one_ne_zero,ite_false,real_twice]
    intro j hj i hi q
    have hi' : i=0 := by omega
    refine ⟨ending p d,az,?_⟩
    rw [line_end,hi',cell]
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num
  · intro n a b v w xs ys hv hw ev ew h1 h2 ih ax ay
    obtain ⟨T,e0,e1,g⟩ := ih (fun t ht => ax t (List.mem_cons_of_mem _ ht))
      (fun t ht => ay t (List.mem_cons_of_mem _ ht))
    let D : Table := fun j i =>
      if i=n+1 then if j=0 then real v.top else real w.top else T j i
    have e (k l : ℕ) (hl : l ≤ n) : D k l=T k l := by
      simp [D,show l ≠ n+1 by omega]
    have d0 : D 0 (n+1) = real v.top := by simp [D]
    have d1 : D 1 (n+1) = real w.top := by simp [D]
    refine ⟨D,d0,d1,?_⟩
    intro j hj i hi q
    rcases hi.eq_or_lt with rfl|u
    · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · refine ⟨v,ax _ List.mem_cons_self,?_⟩
        rw [cell,d0,e _ _ le_rfl,e0,prev,line,plane,ev,real_zero]
        exact sub_le_self _ (real_nonneg _)
      · refine ⟨w,ay _ List.mem_cons_self,?_⟩
        rw [cell,d1,e _ _ le_rfl,e1,prev,d0,line,plane,ew]
        exact sub_le_self _ (real_nonneg _)
    · have l : i ≤ n := by omega
      rw [match_cell (U := T) (fun k l' h => e k l' (h.trans l)) q]
      exact g _ hj _ l q

def coversLine (f : ℝ → ℝ) (v : Tile) :=
  ∀ q ∈ Icc (real v.lo) (real v.hi), line v q ≤ f q

theorem shifted {a : ℕ} (h : chain a ts = true)
    {M : ℕ} {D : Table}
    (hd : ∀ j ≤ 1, ∀ i ≤ M, ∀ q : ℝ, ∃ v ∈ ts, line v q ≤ cell D j i q) :
    ∀ v ∈ ts, coversLine (fun q => roof 1 M D q + ts.length*epsilon) v := by
  intro v hv q hq
  obtain ⟨j,hj,i,hi,e⟩ := roof_eq 1 M D q
  obtain ⟨w,hw,t⟩ := hd j hj i hi q
  simp only [e]
  exact (envelope h hv hq.1 hq.2 w hw).2.2.trans (add_le_add t le_rfl)

theorem payment_lower {f : ℝ → ℝ} (hf : Continuous f)
    (h : Flow m p d n a b x y xs ys) (he : coversLine f (ending p d))
    (ax : ∀ v ∈ xs, coversLine f v) (ay : ∀ w ∈ ys, coversLine f w) :
    credit m a b (real x) (real y) ≤ sum m p d f xs ys + allowance n +
      5/4*(real (total xs)+real (total ys)) := by
  refine Flow.induct (motive := fun n a b x y xs ys =>
    (∀ v ∈ xs, coversLine f v) → (∀ w ∈ ys, coversLine f w) →
    credit m a b (real x) (real y) ≤ sum m p d f xs ys + allowance n +
      5/4*(real (total xs)+real (total ys))) ?_ ?_ h ax ay
  · intro a b hp hd t _ _
    have s := slot_le m (t := ending p d) hp le_rfl (line_cont _) hf he
    rw [line_end,end_constant m hp] at s
    have u := (abs_le.mp (charge_le t (real_nonneg d) (real_le_one hd))).1
    simp only [sum,paid,total,real_zero,credit,toll_zero,real_twice]
    linarith only [s,u]
  · intro n a b v w xs ys hv hw ev ew h1 h2 ih ax ay
    have e := ih (fun t ht => ax t (List.mem_cons_of_mem _ ht))
      (fun t ht => ay t (List.mem_cons_of_mem _ ht))
    have l := slot_le m hv.lo hv.hi (line_cont _) hf (ax _ List.mem_cons_self)
    have u := slot_le m hw.lo hw.hi (line_cont _) hf (ay _ List.mem_cons_self)
    have c := tile_credit hv hw ev ew h1 h2
    rw [split_sum,total,total,real_add,real_add,toll_next]
    linarith only [e,l,u,c]

end
end Prophet58.Band
