import NoThree

/-! Equality in every symbol and at every cut, for orders seven and ten. -/

namespace Balance.Rotation
open Finset Function
variable {n : ℕ}

def budget (n l : ℕ) : ℤ :=
  if l ≤ n/2+1 then cap l else 2*((n:ℤ)-l)-2*↑((n-l)/2-1)

lemma budget_bound (f : Fin n → Fin n) (hf : Function.Bijective f)
    (T : Equiv.Perm (Fin n)) (hp : PathBounds f T) {l : ℕ} (hl : l < n) :
    crossings f T l ≤ budget n l := by
  unfold budget
  split
  · exact (run_estimate f hf T hp hl).1
  · exact (run_estimate f hf T hp hl).2

lemma small_budget (h : n=7 ∨ n=10) : ∑ l ∈ range n, budget n l = low n := by
  rcases h with rfl|rfl <;> norm_num [sum_range_succ,budget,cap,low]

lemma tight {α : Type} (S : Finset α) (f g : α → ℤ)
    (up : ∀ i ∈ S, f i ≤ g i) (lo : ∑ i ∈ S, g i ≤ ∑ i ∈ S, f i)
    {j : α} (hj : j ∈ S) : f j = g j := by
  by_contra h
  have hl : f j < g j := lt_of_le_of_ne (up j hj) h
  exact (not_lt.mpr lo) (sum_lt_sum up ⟨j,hj,hl⟩)

/-- The lower bound for adjacent row pairs leaves no slack in any cut. -/
theorem forced [NeZero n] (P : Layout n) (hn : n=7 ∨ n=10)
    (hp : P.window) (h : Stable P) (g : Stable (rotate P 1 (by omega)))
    (s : Fin n) {l : ℕ} (hl : l < n) :
    crossings (fun i => P.pos i s) (advance P (d:=1) (by omega)) l = budget n l := by
  let T := advance P (d:=1) (by omega)
  let f (t i : Fin n) := P.pos i t
  have up (t : Fin n) (k : ℕ) (hk : k ∈ range n) :
      crossings (f t) T k ≤ budget n k :=
    budget_bound _ (P.col t) T (paths P (by omega) h g t) (mem_range.mp hk)
  have col (t : Fin n) (_ : t ∈ univ) : variation (f t) T ≤ low n := by
    rw [variation_cuts,←small_budget hn]
    exact sum_le_sum (up t)
  have total : (∑ _ : Fin n, low n) ≤ ∑ t, variation (f t) T := by
    change (∑ _ : Fin n, low n) ≤ ∑ t, variation (fun i => P.pos i t) T
    rw [← cycle_total]
    exact sum_le_sum fun i _ => neighbors P (by omega) hp i
  have eq := tight univ (fun t => variation (f t) T) (fun _ => low n)
    col total (mem_univ s)
  change variation (f s) T = low n at eq
  rw [variation_cuts] at eq
  exact tight (range n) (crossings (f s) T) (budget n) (up s)
    (by rw [small_budget hn, eq]) (mem_range.mpr hl)

lemma unique_internal (w : Fin n → ℤ) (hw : ∀ i, w i = 0 ∨ w i = 1)
    (T : Equiv.Perm (Fin n)) (g : ℕ → Fin n) (r : ℕ)
    (hi : Set.InjOn g ↑(range r)) (hp : ∀ j < r, w (g j) = 1 ∧ w (T (g j)) = 1)
    (eq : (∑ i, |w i - w (T i)|) = 2*(∑ i, w i)-2*r)
    (x : Fin n) (hx : ∀ j < r, x ≠ g j) : w x ≠ 1 ∨ w (T x) ≠ 1 := by
  by_contra he
  have a : w x = 1 := by by_contra ne; exact he (Or.inl ne)
  have b : w (T x) = 1 := by by_contra ne; exact he (Or.inr ne)
  let d (j : ℕ) := if j = r then x else g j
  have hd : Set.InjOn d ↑(range (r+1)) := by
    intro i h0 j h1 e
    simp only [mem_coe,mem_range] at h0 h1
    unfold d at e
    split_ifs at e with h0' h1'
    · omega
    · exact False.elim (hx j (by omega) e)
    · exact False.elim (hx i (by omega) e.symm)
    · exact hi (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
  have f (j : ℕ) (hj : j < r+1) : w (d j) = 1 ∧ w (T (d j)) = 1 := by
    unfold d
    split
    · exact ⟨a,b⟩
    · exact hp j (by omega)
  have := saved w hw T d _ hd f
  omega

end Balance.Rotation
