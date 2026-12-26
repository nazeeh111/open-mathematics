import Prophet58.RankTrace

/-! A deletion mark is a posterior mass vector on the rejection ranks
of the full word. Already assigned ranks evolve as martingales. -/
namespace Prophet58.Rank
noncomputable section
open Finset

variable {M j b i : ℕ} {p w z y cap : ℝ} {t : Tree} {v : Vec} {l : Bits}
abbrev Legal (M : ℕ) (cap : ℝ) := Valid M cap (feedback (M-2))

theorem next_rule (hm : 2 ≤ M) (hy : 0 ≤ y) (hu : y ≤ M)
    (hp : 0 < p) (hq : p < 1) (hw : 0 ≤ w) (hw' : w ≤ M)
    (hr : y = req p w (feedback (M-2) w) ∨
      (y ≤ 1-p ∧ w = 0 ∧ feedback (M-2) w = 0)) :
    Rule M y p w (feedback (M-2) w) (debit y p) (factor M y p w) := by
  obtain ⟨m,rfl⟩ : ∃ m, M=m+2 := ⟨M-2,by omega⟩
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.add_sub_cancel] at hu hw' hr ⊢
  exact step_rule hy hu hp hq hw hw' hr

theorem finish_state (hm : 2 ≤ M) (h : State M b y v) (hy : 0 ≤ y) :
    State M 0 0 (finish b y v) := by
  by_cases e : b=0
  · subst b
    exact h.finish hy (by omega)
  rw [finish,if_neg e]
  exact h.complete hy (by omega)

theorem normalized (hm : 2 ≤ M) (a : Legal M cap b y t)
    (h : State M b y v) (u : Path t l) :
    State M 0 0 (posterior M t b y v l) := by
  induction a generalizing l v with
  | full hy => cases u;exact finish_state hm h hy
  | forced hy => cases u;exact finish_state hm h hy
  | step hy hu hp _ hq _ e left _ il ir =>
    have g := next_rule hm hy hu hp hq left.range.1 left.range.2 e
    cases u with
    | take u => exact il (h.left g) u
    | pass u => exact ir (h.right g) u

theorem old (_hm : 2 ≤ M) (a : Legal M cap b y t) (hi : b ≤ i) (hp : 0 < i)
    (v : Vec) : avg t (fun l => posterior M t b y v l i) = v i := by
  induction a generalizing v with
  | full =>
    simp only [avg,posterior,finish]
    split <;> simp [put,pad,hp.ne',not_lt.mpr hi]
  | forced =>
    simp [avg,posterior,finish,put,hp.ne']
  | @step b y p w s r _ _ _ _ _ _ _ _ _ il ir =>
    rw [avg]
    simp only [posterior]
    rw [il hi,ir (by omega)]
    simp only [mult,put,if_neg (by omega : i≠b),add_zero]
    unfold mix up down
    ring

theorem total (hm : 2 ≤ M) (a : Legal M cap b y t)
    (h : State M b y v) (u : Path t l) :
    mass M (posterior M t b y v l) = M := by
  simpa using (normalized hm a h u).total

theorem avg_equal (a : Legal M cap b y t) {F G : Bits → ℝ}
    (e : ∀ l, Path t l → F l = G l) : avg t F = avg t G :=
  le_antisymm (avg_compare a (fun l p => (e l p).le))
    (avg_compare a (fun l p => (e l p).ge))

theorem avg_sum (t : Tree) (a : Finset ℕ) (F : ℕ → Bits → ℝ) :
    avg t (fun l => ∑ i ∈ a, F i l) = ∑ i ∈ a, avg t (F i) := by
  induction t generalizing F with
  | full | forced => rfl
  | step p _ _ s r hl hr =>
    rw [avg,hl (fun i l => F i (true :: l)),hr (fun i l => F i (false :: l))]
    simp only [avg,mix,mul_sum,sum_add_distrib]

def prior (M b : ℕ) (v : Vec) := ∑ i ∈ Ico b M, v i

theorem prior_mean (hm : 2 ≤ M) (a : Legal M cap b y t) (hi : b ≤ i) (hp : 0 < i)
    (v : Vec) : avg t (fun l => prior M i (posterior M t b y v l)) = prior M i v := by
  unfold prior
  rw [avg_sum t _ (fun j l => posterior M t b y v l j)]
  refine sum_congr rfl (fun j hj => ?_)
  have d := (mem_Ico.mp hj).1
  exact old hm a (hi.trans d) (hp.trans_le d) v

theorem split_at (h : b ≤ M) (v : Vec) : mass b v + prior M b v = mass M v := by
  exact sum_range_add_sum_Ico v h

theorem State.prior_eq (h : State M b y v) : prior M b v = M-y := by
  have z : mass b v = 0 := sum_eq_zero (fun i hi => h.initial i (mem_range.mp hi))
  have u := split_at h.size v
  rwa [z,zero_add,h.total] at u

theorem future_mean (hm : 2 ≤ M) (a : Legal M cap b y t) (hp : 0 < b)
    (h : State M b y v) :
    avg t (fun l => mass b (posterior M t b y v l)) = y := by
  have z : avg t (fun l => mass b (posterior M t b y v l)) =
      avg t (fun l => 0 + (-1)*prior M b (posterior M t b y v l) + (M:ℝ)) := by
    apply avg_equal a
    intro l u
    linarith only [split_at h.size (posterior M t b y v l),total hm a h u]
  rw [z, avg_shift t (fun _ => 0) (fun l => prior M b (posterior M t b y v l)),
    avg_const,prior_mean hm a le_rfl hp,h.prior_eq]
  ring

end
end Prophet58.Rank
