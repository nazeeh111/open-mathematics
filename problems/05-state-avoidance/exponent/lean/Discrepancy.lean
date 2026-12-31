import Std

namespace Avoidance

/- A triangular matrix of tests on integer columns has rank at most the
   number of coordinates. Elimination below does not require a field. -/
private theorem triangle {S : Type} (ℓ : Nat) (D : List S)
    (L : Nat → (S → Int) → Int) (f : Nat → S → Int)
    (zero : ∀ i, L i (fun _ => 0) = 0)
    (lin : ∀ i (a b : Int) g h,
      L i (fun x => a * g x - b * h x) = a * L i g - b * L i h)
    (support : ∀ i x, x ∉ D → f i x = 0)
    (diag : ∀ i, i < ℓ → L i (f i) ≠ 0)
    (below : ∀ i j, j < i → i < ℓ → L i (f j) = 0) : ℓ ≤ D.length := by
  classical
  induction ℓ generalizing D L f with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have exists_pivot : ∃ x, f 0 x ≠ 0 := by
      apply Classical.byContradiction
      intro none
      have fe : f 0 = fun _ => 0 := by
        funext x
        exact Classical.byContradiction fun h => none ⟨x,h⟩
      exact diag 0 (Nat.zero_lt_succ _) (fe ▸ zero 0)
    obtain ⟨p,hp⟩ := exists_pivot
    have pm : p ∈ D := Classical.byContradiction fun h => hp (support 0 p h)
    let g := fun i x => f 0 p * f (i+1) x - f (i+1) p * f 0 x
    have newSupport : ∀ i x, x ∉ D.erase p → g i x = 0 := by
      intro i x h
      by_cases e : x = p
      · subst x; simp [g, Int.mul_comm]
      · have h' : x ∉ D := fun h₀ => h ((List.mem_erase_of_ne e).mpr h₀)
        simp [g,support _ _ h']
    have newDiag : ∀ i, i < k → L (i+1) (g i) ≠ 0 := by
      intro i hi
      unfold g
      rw [lin, below (i+1) 0 (by omega) (by omega), Int.mul_zero, Int.sub_zero]
      exact Int.mul_ne_zero hp (diag (i+1) (by omega))
    have newBelow : ∀ i j, j < i → i < k → L (i+1) (g j) = 0 := by
      intro i j h hi
      unfold g
      rw [lin, below (i+1) 0 (by omega) (by omega),
        below (i+1) (j+1) (by omega) (by omega)]
      simp
    have red := ih (D.erase p) (fun i => L (i+1)) g
      (fun i => zero (i+1)) (fun i => lin (i+1)) newSupport newDiag newBelow
    rw [List.length_erase_of_mem pm] at red
    have := List.length_pos_of_mem pm
    omega

variable {S A : Type}

def total (D : List S) (f : S → Int) := (D.map f).sum

private theorem total_linear (D : List S) (a b : Int) (g h : S → Int) :
    total D (fun x => a * g x - b * h x) = a * total D g - b * total D h := by
  induction D with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [ih]
    omega

theorem shortest {P : List A → Prop} (w : List A) (ok : P w) :
    ∃ z, P z ∧ ∀ u : List A, u.length < z.length → ¬ P u := by
  classical
  generalize hw : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases h : ∃ u, P u ∧ u.length < w.length
    · obtain ⟨u,hu,l⟩ := h
      exact ih _ (by omega : u.length < n) u hu rfl
    exact ⟨w,ok,fun u l hu => h ⟨u,hu,l⟩⟩

/-- If an integer-weighted observation ever differs from the constant h,
    a word of length at most the length of the state list Q witnesses it. -/
theorem discrepancy (step : S → A → S) (Q D : List S)
    (cover : ∀ x, x ∈ Q) (h : Nat) (value : S → Int)
    (event : ∃ w : List A, total D (fun x => value (w.foldl step x)) ≠ h) :
    ∃ w : List A, w.length ≤ Q.length ∧
      total D (fun x => value (w.foldl step x)) ≠ h ∧
      ∀ u : List A, u.length < w.length →
        total D (fun x => value (u.foldl step x)) = h := by
  classical
  obtain ⟨z,hz⟩ := event
  obtain ⟨w,hw,no⟩ := shortest
    (P:=fun v => total D (fun x => value (v.foldl step x)) ≠ h) z hz
  have shorter : ∀ u : List A, u.length < w.length →
      total D (fun x => value (u.foldl step x)) = h :=
    fun u l => Classical.byContradiction (no u l)
  refine ⟨w,?_,hw,shorter⟩
  let C : List (Option S) := none :: Q.map some
  let pref := fun i => w.take (w.length-i)
  let suff := fun i => w.drop (w.length-i)
  let L := fun i (g : Option S → Int) =>
    total D (fun x => g (some ((pref i).foldl step x))) - (h:Int) * g none
  let f := fun j (x : Option S) => match x with
    | none => (1 : Int)
    | some y => value ((suff j).foldl step y)
  have zero : ∀ i, L i (fun _ => 0) = 0 := by
    intro i
    have e : total D (fun _ => 0) = 0 := by
      have aux : ∀ B : List S, total B (fun _ => 0) = 0 := by
        intro B
        induction B with
        | nil => rfl
        | cons a B ih => simp [total] at ih ⊢; exact ih
      exact aux D
    simp [L,e]
  have linear : ∀ i (a b : Int) g v,
      L i (fun x => a * g x - b * v x) = a * L i g - b * L i v := by
    intro i a b g v
    unfold L
    rw [total_linear D a b (fun x => g (some ((pref i).foldl step x)))
        (fun x => v (some ((pref i).foldl step x)))]
    simp only [Int.mul_sub, Int.mul_add, Int.mul_left_comm (h:Int) a,
      Int.mul_left_comm (h:Int) b]
    omega
  have support : ∀ i x, x ∉ C → f i x = 0 := by
    intro i x hc
    exfalso
    apply hc
    cases x with
    | none => simp [C]
    | some x =>
      simp [C,cover x]
  have split : ∀ i j, L i (f j) =
      total D (fun x => value ((pref i ++ suff j).foldl step x)) - (h:Int) := by
    intro i j
    simp only [L,f,List.foldl_append, Int.mul_one]
  have diag : ∀ i, i < w.length+1 → L i (f i) ≠ 0 := by
    intro i _
    rw [split]
    have e : pref i ++ suff i = w := List.take_append_drop _ _
    rw [e]
    omega
  have below : ∀ i j, j < i → i < w.length+1 → L i (f j) = 0 := by
    intro i j hji hi
    have len : (pref i ++ suff j).length < w.length := by
      simp only [pref,suff,List.length_append,List.length_take,List.length_drop]
      omega
    rw [split,shorter _ len,Int.sub_self]
  have bound := triangle (w.length+1) C L f zero linear support diag below
  simp only [C,List.length_cons,List.length_map] at bound
  omega

end Avoidance
