import Prophet58.TrioFlow
import Prophet58.BandTable

/-! Assemble a single table of Bellman entries from the three streams.
The shifted lines give lower bounds on all its cells. -/
namespace Prophet58.Trio
noncomputable section
set_option maxRecDepth 2600
open Threshold hiding line
open Set
open Band (Tile line plane real real_add real_nonneg real_le_one real_zero real_twice
  total ending line_end line_cont charge_le chain epsilon envelope coversLine match_cell)

variable {m p d n a b c x y z : ℕ} {xs ys zs ts : List Tile}

theorem materialize (h : Flow m p d n a b c x y z xs ys zs)
    (ax : ∀ v ∈ xs, v ∈ ts) (ay : ∀ v ∈ ys, v ∈ ts) (az : ∀ v ∈ zs, v ∈ ts)
    (ae : ending p d ∈ ts) :
    ∃ T : Table, T 0 n = real x ∧ T 1 n = real y ∧ T 2 n = real z ∧
      ∀ j ≤ 2, ∀ i ≤ n, ∀ q : ℝ, ∃ v ∈ ts, line v q ≤ cell T j i q := by
  refine Flow.induct (motive := fun n _ _ _ x y z xs ys zs =>
    (∀ v ∈ xs, v ∈ ts) → (∀ v ∈ ys, v ∈ ts) → (∀ v ∈ zs, v ∈ ts) →
    ∃ T : Table, T 0 n = real x ∧ T 1 n = real y ∧ T 2 n = real z ∧
      ∀ j ≤ 2, ∀ i ≤ n, ∀ q : ℝ, ∃ v ∈ ts, line v q ≤ cell T j i q)
    ?_ ?_ h ax ay az
  · intro a b c hp hd t _ _ _
    refine ⟨fun j _ => ((j:ℝ)+1)*real d,?_,?_,?_,?_⟩
    · norm_num
    · norm_num [real_twice]
    · norm_num [real_thrice]
    intro j hj i hi q
    have hi' : i=0 := by omega
    refine ⟨ending p d,ae,?_⟩
    rw [line_end,hi',cell]
    rw [le_div_iff₀ (by positivity),mul_comm]
  · intro n a b c v w u xs ys zs hv hw hu ev ew eu h1 h2 h3 ih ax ay az
    obtain ⟨T,e0,e1,e2,g⟩ := ih (fun t ht => ax t (List.mem_cons_of_mem _ ht))
      (fun t ht => ay t (List.mem_cons_of_mem _ ht))
      (fun t ht => az t (List.mem_cons_of_mem _ ht))
    let D : Table := fun j i => if i=n+1 then
      (if j=0 then real v.top else if j=1 then real w.top else real u.top) else T j i
    have e (k l : ℕ) (hl : l ≤ n) : D k l=T k l := by
      simp [D,show l ≠ n+1 by omega]
    have d0 : D 0 (n+1) = real v.top := by simp [D]
    have d1 : D 1 (n+1) = real w.top := by simp [D]
    have d2 : D 2 (n+1) = real u.top := by simp [D]
    refine ⟨D,d0,d1,d2,?_⟩
    intro j hj i hi q
    rcases hi.eq_or_lt with rfl|l
    · rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
      · refine ⟨v,ax _ List.mem_cons_self,?_⟩
        rw [cell,d0,e _ _ le_rfl,e0,prev,line,plane,ev,real_zero]
        exact sub_le_self _ (real_nonneg _)
      · refine ⟨w,ay _ List.mem_cons_self,?_⟩
        rw [cell,d1,e _ _ le_rfl,e1,prev,d0,line,plane,ew]
        exact sub_le_self _ (real_nonneg _)
      · refine ⟨u,az _ List.mem_cons_self,?_⟩
        rw [cell,d2,e _ _ le_rfl,e2,prev,d1,line,plane,eu]
        exact sub_le_self _ (real_nonneg _)
    · have li : i ≤ n := by omega
      rw [match_cell (U := T) (fun k l' h => e k l' (h.trans li)) q]
      exact g _ hj _ li q

theorem shifted {a : ℕ} (h : chain a ts = true)
    {M : ℕ} {D : Table}
    (hd : ∀ j ≤ 2, ∀ i ≤ M, ∀ q : ℝ, ∃ v ∈ ts, line v q ≤ cell D j i q) :
    ∀ v ∈ ts, coversLine (fun q => roof 2 M D q + ts.length*epsilon) v := by
  intro v hv q hq
  obtain ⟨j,hj,i,hi,e⟩ := roof_eq 2 M D q
  obtain ⟨w,hw,t⟩ := hd j hj i hi q
  simp only [e]
  exact (envelope h hv hq.1 hq.2 w hw).2.2.trans (add_le_add t le_rfl)

theorem payment_lower {f : ℝ → ℝ} (hf : Continuous f)
    (h : Flow m p d n a b c x y z xs ys zs) (he : coversLine f (ending p d))
    (ax : ∀ v ∈ xs, coversLine f v) (ay : ∀ w ∈ ys, coversLine f w)
    (az : ∀ u ∈ zs, coversLine f u) :
    credit m a b c (real x) (real y) (real z) ≤ sum m p d f xs ys zs + allowance n +
      5/4*(real (total xs)+real (total ys)+real (total zs)) := by
  refine Flow.induct (motive := fun n a b c x y z xs ys zs =>
    (∀ v ∈ xs, coversLine f v) → (∀ w ∈ ys, coversLine f w) → (∀ u ∈ zs, coversLine f u) →
    credit m a b c (real x) (real y) (real z) ≤ sum m p d f xs ys zs + allowance n +
      5/4*(real (total xs)+real (total ys)+real (total zs))) ?_ ?_ h ax ay az
  · intro a b c hp hd t _ _ _
    have s := slot_le m (t := ending p d) hp le_rfl (line_cont _) hf he
    rw [line_end,end_constant m hp] at s
    have u := (abs_le.mp (charge_le t (real_nonneg d) (real_le_one hd))).1
    simp only [sum,paid,total,real_zero,credit,toll_zero,real_twice,real_thrice]
    linarith only [s,u]
  · intro n a b c v w u xs ys zs hv hw hu ev ew eu h1 h2 h3 ih ax ay az
    have e := ih (fun t ht => ax t (List.mem_cons_of_mem _ ht))
      (fun t ht => ay t (List.mem_cons_of_mem _ ht))
      (fun t ht => az t (List.mem_cons_of_mem _ ht))
    have l := slot_le m hv.lo hv.hi (line_cont _) hf (ax _ List.mem_cons_self)
    have r := slot_le m hw.lo hw.hi (line_cont _) hf (ay _ List.mem_cons_self)
    have o := slot_le m hu.lo hu.hi (line_cont _) hf (az _ List.mem_cons_self)
    have hc := tile_credit hv hw hu ev ew eu h1 h2 h3
    rw [split_sum,total,total,total,real_add,real_add,real_add,toll_next]
    linarith only [e,l,r,o,hc]

end
end Prophet58.Trio
